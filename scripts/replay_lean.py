#!/usr/bin/env python3
"""Independent Lean 4 kernel replay via `leanchecker` across all built project modules.

Auto-discovers `Warmup` and every top-level target under `lean/Conjectures/`
— zero hardcoded theorem lists — and verifies:
  1. `lean/Conjectures.lean` is strictly an import-only aggregator (no declarations),
     so replaying every `Conjectures.*` subtree separately never misses a constant
     while keeping peak RSS bounded as the repository grows.
  2. Every `.lean` module under `lean/Conjectures/` (plus `Warmup`) is actually
     reported as replayed by `leanchecker -v` (zero missed modules, zero redundant
     duplicate prefix replays).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

IMPORT_LINE_RE = re.compile(r"^import\s+[A-Za-z0-9_.]+$")
REPLAY_LINE_RE = re.compile(r"^replaying\s+([A-Za-z0-9_.]+)$")


def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if i + 1 < n and src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif i + 1 < n and src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if i + 1 < n and src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif i + 1 < n and src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    if depth != 0:
        raise ValueError("Unterminated Lean block comment in Conjectures.lean")
    return "".join(out)


def verify_import_only_aggregator(lean_dir: Path) -> None:
    """Fail closed if `lean/Conjectures.lean` contains anything besides imports/comments."""
    agg = lean_dir / "Conjectures.lean"
    if not agg.is_file():
        raise ValueError(f"Missing aggregator file: {agg}")
    stripped = strip_lean_comments(agg.read_text(encoding="utf-8"))
    for lineno, raw in enumerate(stripped.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if not IMPORT_LINE_RE.match(line):
            raise ValueError(
                f"lean/Conjectures.lean:{lineno} must be import-only (found: {line!r})"
            )


def discover_targets(lean_dir: Path) -> tuple[set[str], list[tuple[str, int]]]:
    """Return (all expected module names, [(Conjectures.* target, module_count)]).

    `leanchecker <target>` replays every module whose name equals `<target>` or
    has `<target>.` as a prefix. Whenever a directory under `lean/Conjectures/`
    has a sibling `<Dir>.lean` file, `<prefix>.<Dir>` covers both that file and
    its subtree with zero duplicate replay. Whenever a directory has NO sibling
    `.lean` file (e.g. `Alspach/`, `TuzaFive/`, `Schrijver/`), we recursively
    split it into independent child targets so multi-file subtrees replay in
    parallel across workers instead of serializing under one prefix target.
    """
    verify_import_only_aggregator(lean_dir)
    expected: set[str] = {"Warmup"}
    counts: dict[str, int] = {}
    conj_dir = lean_dir / "Conjectures"

    def collect(directory: Path) -> None:
        lean_files = sorted(
            p for p in directory.iterdir() if p.is_file() and p.suffix == ".lean"
        )
        subdirs = sorted(p for p in directory.iterdir() if p.is_dir())
        file_stems = {p.stem for p in lean_files}

        for f in lean_files:
            rel = f.relative_to(lean_dir).with_suffix("")
            mod = ".".join(rel.parts)
            expected.add(mod)
            sub_count = 0
            sub = directory / f.stem
            if sub.is_dir():
                for sp in sorted(sub.rglob("*.lean")):
                    srel = sp.relative_to(lean_dir).with_suffix("")
                    expected.add(".".join(srel.parts))
                    sub_count += 1
            counts[mod] = 1 + sub_count

        for sub in subdirs:
            if sub.name in file_stems:
                continue
            collect(sub)

    if conj_dir.is_dir():
        collect(conj_dir)

    # Longest-processing-time-first ordering (by module count, then name) keeps
    # parallel workers balanced.
    targets = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))
    return expected, targets


def main() -> int:
    parser = argparse.ArgumentParser(description="Replay Lean 4 modules with leanchecker.")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(3, max(1, os.cpu_count() or 1)),
        help="Number of concurrent leanchecker processes (default: min(3, cpu_count)).",
    )
    parser.add_argument(
        "--threads-per-job",
        type=int,
        default=1,
        help="LEAN_NUM_THREADS per leanchecker process to bound peak RAM (default: 1).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=1800,
        help="Per-target leanchecker timeout in seconds (default: 1800).",
    )
    args = parser.parse_args()

    lean_dir = args.repo / "lean"
    expected_modules, conj_targets = discover_targets(lean_dir)

    if shutil.which("lake") is None:
        print("ERROR: `lake` not found on PATH", file=sys.stderr)
        return 1

    jobs = max(1, args.jobs)
    threads_per_job = max(1, args.threads_per_job)
    timeout_sec = max(1, args.timeout)
    child_env = os.environ.copy()
    child_env["LEAN_NUM_THREADS"] = str(threads_per_job)

    print(
        f"Replaying {len(expected_modules)} module(s) across {1 + len(conj_targets)} target(s) "
        f"with leanchecker (jobs={jobs}, threads_per_job={threads_per_job}, timeout={timeout_sec}s)...",
        flush=True,
    )

    def replay_one(target: str) -> tuple[str, int, str, str]:
        try:
            res = subprocess.run(
                ["lake", "env", "leanchecker", "-v", target],
                cwd=lean_dir,
                env=child_env,
                text=True,
                capture_output=True,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired as exc:
            out = exc.stdout if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", "replace")
            err = exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", "replace")
            err = f"{err}\nERROR: leanchecker timed out after {timeout_sec}s on {target}\n"
            return target, 124, out, err
        return target, res.returncode, res.stdout, res.stderr

    replayed: set[str] = set()
    duplicates: list[str] = []

    def handle_result(target: str, rc: int, out: str, err: str) -> int:
        print(f"=== leanchecker replay: {target} ===", flush=True)
        if out:
            print(out, end="", flush=True)
            for line in out.splitlines():
                m = REPLAY_LINE_RE.match(line.strip())
                if m:
                    mod = m.group(1)
                    if mod in replayed:
                        duplicates.append(mod)
                    replayed.add(mod)
        if err:
            print(err, end="", file=sys.stderr, flush=True)
        if rc != 0:
            print(f"ERROR: leanchecker failed on target {target} (exit {rc})", file=sys.stderr)
            return rc
        return 0

    # Run Warmup alone first (it imports all of Mathlib, ~6 GB RSS) so it never
    # overlaps with Conjectures.* targets on 16 GB CI runners.
    rc = handle_result(*replay_one("Warmup"))
    if rc != 0:
        return rc

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = [executor.submit(replay_one, target) for target, _ in conj_targets]
        for fut in concurrent.futures.as_completed(futures):
            rc = handle_result(*fut.result())
            if rc != 0:
                for pending in futures:
                    pending.cancel()
                return rc

    if duplicates:
        print(
            f"ERROR: leanchecker replayed {len(duplicates)} duplicate module(s): {sorted(set(duplicates))}",
            file=sys.stderr,
        )
        return 1

    missing = sorted(expected_modules - replayed)
    if missing:
        print(
            f"ERROR: leanchecker missed {len(missing)} expected module(s): {missing}",
            file=sys.stderr,
        )
        return 1

    print(f"replay_lean.py: PASS ({len(replayed)} module(s) replayed across {1 + len(conj_targets)} target(s))")
    return 0


if __name__ == "__main__":
    sys.exit(main())
