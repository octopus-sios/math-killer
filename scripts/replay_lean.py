#!/usr/bin/env python3
"""Scalable Lean 4 build, axiom audit, and independent `leanchecker` kernel replay.

Auto-discovers `Warmup` and every `.lean` module under `lean/Conjectures/`
— zero hardcoded theorem lists — and enforces:
  1. `lean/Conjectures.lean` is strictly an import-only aggregator (no declarations),
     so building, auditing, and replaying disjoint `Conjectures.*` units never misses
     a constant while eliminating monolithic full-repo single-process imports.
  2. `--build`: builds `Warmup` alone first, then builds every discovered
     `Conjectures.*` module in bounded chunks via Lake (never building monolithic
     `Conjectures` or `ProofAudit`).
  3. `--audit`: verifies every discovered module in bounded disjoint batches via
     `lake env lean --stdin`, asserting `math_killer_warmup` in `Warmup` and that
     every project axiom, theorem, and non-internal definition uses ONLY Lean's
     standard logical axioms `{propext, Classical.choice, Quot.sound}` — 100%
     coverage, zero double-counting.
  4. `--replay` (default when no phase flag is given): runs independent kernel
     replay via `lake env leanchecker -v` across `Warmup` + every disjoint
     `Conjectures.*` target, asserting zero missed or duplicate modules.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

IMPORT_LINE_RE = re.compile(r"^import\s+[A-Za-z0-9_.]+$")
REPLAY_LINE_RE = re.compile(r"^replaying\s+([A-Za-z0-9_.]+)$")
AUDIT_PASS_RE = re.compile(
    r"AUDIT_BATCH_PASS:\s+modules=(\d+)\s+theorems=(\d+)\s+definitions=(\d+)"
)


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


def filter_subset(
    expected_modules: set[str],
    conj_targets: list[tuple[str, int]],
    requested: list[str],
) -> tuple[set[str], list[tuple[str, int]]]:
    """Filter expected modules and replay targets to an explicit `--targets` subset."""
    selected_modules: set[str] = set()
    for req in requested:
        matches = {m for m in expected_modules if m == req or m.startswith(req + ".")}
        if not matches:
            raise ValueError(f"Requested target matched no discovered Lean modules: {req!r}")
        selected_modules.update(matches)

    selected_targets: list[tuple[str, int]] = []
    covered_conj: set[str] = set()
    for target, _ in conj_targets:
        t_mods = {m for m in selected_modules if m == target or m.startswith(target + ".")}
        if t_mods:
            # If the user asked for a child submodule inside a target with a sibling .lean,
            # replay only the matching sub-targets instead of the whole parent target.
            if target in t_mods:
                selected_targets.append((target, len(t_mods)))
                covered_conj.update(t_mods)
            else:
                for m in sorted(t_mods):
                    selected_targets.append((m, 1))
                    covered_conj.add(m)

    missing_conj = (selected_modules - {"Warmup"}) - covered_conj
    if missing_conj:
        raise ValueError(f"Internal error: uncovered subset modules: {sorted(missing_conj)}")

    selected_targets.sort(key=lambda kv: (-kv[1], kv[0]))
    return selected_modules, selected_targets


def build_audit_batches(
    selected_modules: set[str], max_batch_size: int
) -> tuple[bool, list[tuple[str, list[str]]]]:
    """Partition selected modules into (has_warmup, [(batch_label, [modules])]).

    Groups `Conjectures.*` modules by top-level conjecture (`Conjectures.<Top>`),
    splits very large conjectures into chunks of at most `max_batch_size`, and
    bin-packs smaller conjectures into batches of at most `max_batch_size`.
    Guarantees a disjoint exact partition of `selected_modules - {"Warmup"}`.
    """
    has_warmup = "Warmup" in selected_modules
    conj_mods = sorted(m for m in selected_modules if m != "Warmup")
    if not conj_mods:
        return has_warmup, []

    by_top: dict[str, list[str]] = defaultdict(list)
    for mod in conj_mods:
        parts = mod.split(".")
        top = f"{parts[0]}.{parts[1]}" if len(parts) >= 2 else mod
        by_top[top].append(mod)

    batches: list[tuple[str, list[str]]] = []
    small_groups: list[tuple[str, list[str]]] = []

    for top in sorted(by_top):
        mods = by_top[top]
        if len(mods) > max_batch_size:
            chunks = [mods[i : i + max_batch_size] for i in range(0, len(mods), max_batch_size)]
            for idx, chunk in enumerate(chunks, 1):
                batches.append((f"{top}[{idx}/{len(chunks)}]", chunk))
        elif len(mods) == max_batch_size:
            batches.append((top, mods))
        else:
            small_groups.append((top, mods))

    # First-fit decreasing bin packing for smaller conjecture groups.
    small_groups.sort(key=lambda kv: (-len(kv[1]), kv[0]))
    bins: list[tuple[list[str], list[str]]] = []  # ([group_names], [modules])
    for top, mods in small_groups:
        placed = False
        for names, bmods in bins:
            if len(bmods) + len(mods) <= max_batch_size:
                names.append(top)
                bmods.extend(mods)
                placed = True
                break
        if not placed:
            bins.append(([top], list(mods)))

    for idx, (names, bmods) in enumerate(bins, 1):
        bmods.sort()
        if len(names) == 1:
            label = names[0]
        else:
            label = f"batch-{idx:02d} ({len(bmods)} mods, {names[0]}..{names[-1]})"
        batches.append((label, bmods))

    # Largest-first keeps parallel workers balanced.
    batches.sort(key=lambda kv: (-len(kv[1]), kv[0]))

    # Assert exact disjoint partition.
    seen: set[str] = set()
    for _, bmods in batches:
        for m in bmods:
            if m in seen:
                raise AssertionError(f"Duplicate module in audit batches: {m}")
            seen.add(m)
    if seen != set(conj_mods):
        raise AssertionError("Audit batches do not exactly partition Conjectures modules")

    return has_warmup, batches


def make_audit_lean_source(batch_mods: list[str], check_warmup: bool) -> str:
    """Build the self-contained Lean 4 axiom-audit script for one disjoint batch."""
    lines = [f"import {mod}" for mod in batch_mods]
    lines.extend(
        [
            "import Lean.Elab.Command",
            "import Lean.Util.CollectAxioms",
            "import Lean.PrivateName",
            "",
            "open Lean Elab Command in",
            "run_cmd do",
        ]
    )
    if check_warmup:
        lines.extend(
            [
                "  let required : Array Name := #[`math_killer_warmup]",
                "  for name in required do",
                "    let _ ← getConstInfo name",
            ]
        )
    mod_names_literal = ", ".join(f"`{mod}" for mod in batch_mods)
    lines.extend(
        [
            "  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]",
            f"  let targetMods : Array Name := #[{mod_names_literal}]",
            "  let env ← getEnv",
            "  let mut targetIdxs : Array ModuleIdx := #[]",
            "  for m in targetMods do",
            "    match env.getModuleIdx? m with",
            "    | some idx => targetIdxs := targetIdxs.push idx",
            "    | none => throwError \"Expected module not loaded in audit environment: {m}\"",
            "  let mut thmCount : Nat := 0",
            "  let mut defCount : Nat := 0",
            "  for (name, info) in env.constants.toList do",
            "    let inBatch := match env.getModuleIdxFor? name with",
            "      | some idx => targetIdxs.contains idx",
            "      | none => false",
            "    if inBatch then",
            "      match info with",
            "      | .axiomInfo _ =>",
            "        unless allowed.contains name do",
            "          throwError \"Unapproved project axiom: {name}\"",
            "      | .thmInfo _ =>",
            "        thmCount := thmCount + 1",
            "        for axiomName in ← collectAxioms name do",
            "          unless allowed.contains axiomName do",
            "            throwError \"Unapproved axiom {axiomName} in theorem {name}\"",
            "      | .defnInfo _ =>",
            "        if !name.isInternal && !isAuxRecursor env name then",
            "          defCount := defCount + 1",
            "          for axiomName in ← collectAxioms name do",
            "            unless allowed.contains axiomName do",
            "              throwError \"Unapproved axiom {axiomName} in definition {name}\"",
            "      | _ => pure ()",
            "  logInfo m!\"AUDIT_BATCH_PASS: modules={targetMods.size} theorems={thmCount} definitions={defCount}\"",
            "",
        ]
    )
    return "\n".join(lines)


def run_build_phase(
    lean_dir: Path,
    selected_modules: set[str],
    timeout_sec: int,
    build_chunk_size: int = 200,
) -> int:
    """Build Warmup alone first, then all selected Conjectures.* modules in bounded chunks."""
    has_warmup = "Warmup" in selected_modules
    conj_mods = sorted(m for m in selected_modules if m != "Warmup")
    chunks = [
        conj_mods[i : i + build_chunk_size]
        for i in range(0, len(conj_mods), build_chunk_size)
    ]
    total_steps = (1 if has_warmup else 0) + len(chunks)
    print(
        f"Building {len(selected_modules)} module(s) across {total_steps} lake build batch(es) "
        f"(no monolithic Conjectures/ProofAudit import)...",
        flush=True,
    )

    def run_lake_build(label: str, mods: list[str]) -> int:
        print(f"=== lake build ({label}: {len(mods)} module(s)) ===", flush=True)
        try:
            res = subprocess.run(
                ["lake", "build", *mods],
                cwd=lean_dir,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired:
            print(
                f"ERROR: lake build timed out after {timeout_sec}s on {label}",
                file=sys.stderr,
                flush=True,
            )
            return 124
        if res.returncode != 0:
            print(
                f"ERROR: lake build failed on {label} (exit {res.returncode})",
                file=sys.stderr,
                flush=True,
            )
            return res.returncode
        return 0

    if has_warmup:
        rc = run_lake_build("Warmup", ["Warmup"])
        if rc != 0:
            return rc

    for idx, chunk in enumerate(chunks, 1):
        rc = run_lake_build(f"Conjectures chunk {idx}/{len(chunks)}", chunk)
        if rc != 0:
            return rc

    print(f"replay_lean.py --build: PASS ({len(selected_modules)} module(s) built)", flush=True)
    return 0


def run_audit_phase(
    lean_dir: Path,
    selected_modules: set[str],
    jobs: int,
    threads_per_job: int,
    memory_mb: int,
    audit_batch_size: int,
    timeout_sec: int,
) -> int:
    """Run bounded per-batch axiom verification across 100% of selected modules."""
    has_warmup, conj_batches = build_audit_batches(selected_modules, audit_batch_size)
    total_batches = (1 if has_warmup else 0) + len(conj_batches)
    child_env = os.environ.copy()
    child_env["LEAN_NUM_THREADS"] = str(threads_per_job)

    print(
        f"Auditing {len(selected_modules)} module(s) across {total_batches} batch(es) "
        f"(jobs={jobs}, threads_per_job={threads_per_job}, memory_mb={memory_mb}, "
        f"batch_size<={audit_batch_size}, timeout={timeout_sec}s)...",
        flush=True,
    )

    def audit_one(
        label: str, mods: list[str], check_warmup: bool, mem_limit: int
    ) -> tuple[str, list[str], int, str, str]:
        src = make_audit_lean_source(mods, check_warmup=check_warmup)
        cmd = ["lake", "env", "lean", f"-j{threads_per_job}", f"-M{mem_limit}", "--stdin"]
        try:
            res = subprocess.run(
                cmd,
                input=src,
                cwd=lean_dir,
                env=child_env,
                text=True,
                capture_output=True,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired as exc:
            out = (
                exc.stdout
                if isinstance(exc.stdout, str)
                else (exc.stdout or b"").decode("utf-8", "replace")
            )
            err = (
                exc.stderr
                if isinstance(exc.stderr, str)
                else (exc.stderr or b"").decode("utf-8", "replace")
            )
            err = f"{err}\nERROR: axiom audit timed out after {timeout_sec}s on {label}\n"
            return label, mods, 124, out, err
        return label, mods, res.returncode, res.stdout, res.stderr

    audited_modules: set[str] = set()
    total_theorems = 0
    total_definitions = 0

    def handle_audit_result(
        label: str, mods: list[str], rc: int, out: str, err: str
    ) -> int:
        nonlocal total_theorems, total_definitions
        print(f"=== axiom audit: {label} ({len(mods)} module(s)) ===", flush=True)
        if out:
            print(out, end="", flush=True)
        if err:
            print(err, end="", file=sys.stderr, flush=True)
        if rc != 0:
            print(f"ERROR: axiom audit failed on {label} (exit {rc})", file=sys.stderr)
            return rc
        matches = AUDIT_PASS_RE.findall(out)
        if len(matches) != 1:
            print(
                f"ERROR: axiom audit did not emit exactly one AUDIT_BATCH_PASS line on {label}",
                file=sys.stderr,
            )
            return 1
        m_cnt, t_cnt, d_cnt = (int(x) for x in matches[0])
        if m_cnt != len(mods):
            print(
                f"ERROR: audit module count mismatch on {label}: expected {len(mods)}, got {m_cnt}",
                file=sys.stderr,
            )
            return 1
        for m in mods:
            if m in audited_modules:
                print(f"ERROR: duplicate audited module: {m}", file=sys.stderr)
                return 1
            audited_modules.add(m)
        total_theorems += t_cnt
        total_definitions += d_cnt
        return 0

    # Run Warmup alone first (imports all of Mathlib, ~6 GB RSS) with extra headroom.
    if has_warmup:
        warmup_mem = max(8192, memory_mb)
        rc = handle_audit_result(*audit_one("Warmup", ["Warmup"], True, warmup_mem))
        if rc != 0:
            return rc

    if conj_batches:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
            futures = [
                executor.submit(audit_one, label, mods, False, memory_mb)
                for label, mods in conj_batches
            ]
            for fut in concurrent.futures.as_completed(futures):
                rc = handle_audit_result(*fut.result())
                if rc != 0:
                    for pending in futures:
                        pending.cancel()
                    return rc

    missing = sorted(selected_modules - audited_modules)
    if missing:
        print(
            f"ERROR: axiom audit missed {len(missing)} module(s): {missing}",
            file=sys.stderr,
        )
        return 1

    print(
        f"replay_lean.py --audit: PASS ({len(audited_modules)} module(s), "
        f"{total_theorems} theorem(s), {total_definitions} definition(s) use only "
        f"propext, Classical.choice, Quot.sound)",
        flush=True,
    )
    return 0


def run_replay_phase(
    lean_dir: Path,
    selected_modules: set[str],
    conj_targets: list[tuple[str, int]],
    jobs: int,
    threads_per_job: int,
    timeout_sec: int,
) -> int:
    """Run independent kernel replay via `leanchecker -v` across selected targets."""
    has_warmup = "Warmup" in selected_modules
    total_targets = (1 if has_warmup else 0) + len(conj_targets)
    child_env = os.environ.copy()
    child_env["LEAN_NUM_THREADS"] = str(threads_per_job)

    print(
        f"Replaying {len(selected_modules)} module(s) across {total_targets} target(s) "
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
            out = (
                exc.stdout
                if isinstance(exc.stdout, str)
                else (exc.stdout or b"").decode("utf-8", "replace")
            )
            err = (
                exc.stderr
                if isinstance(exc.stderr, str)
                else (exc.stderr or b"").decode("utf-8", "replace")
            )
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
            print(
                f"ERROR: leanchecker failed on target {target} (exit {rc})",
                file=sys.stderr,
            )
            return rc
        return 0

    # Run Warmup alone first (it imports all of Mathlib, ~6 GB RSS) so it never
    # overlaps with Conjectures.* targets on 16 GB CI runners.
    if has_warmup:
        rc = handle_result(*replay_one("Warmup"))
        if rc != 0:
            return rc

    if conj_targets:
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
            f"ERROR: leanchecker replayed {len(duplicates)} duplicate module(s): "
            f"{sorted(set(duplicates))}",
            file=sys.stderr,
        )
        return 1

    missing = sorted(selected_modules - replayed)
    if missing:
        print(
            f"ERROR: leanchecker missed {len(missing)} expected module(s): {missing}",
            file=sys.stderr,
        )
        return 1

    print(
        f"replay_lean.py: PASS ({len(replayed)} module(s) replayed across {total_targets} target(s))",
        flush=True,
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Per-target Lean 4 build, axiom audit, and leanchecker kernel replay."
    )
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument(
        "--list",
        action="store_true",
        help="List discovered modules, audit batches, and replay targets, then exit.",
    )
    parser.add_argument(
        "--build",
        action="store_true",
        help="Build Warmup and all discovered Conjectures.* modules (no monolithic Conjectures/ProofAudit).",
    )
    parser.add_argument(
        "--audit",
        action="store_true",
        help="Run bounded per-batch axiom verification via `lake env lean --stdin`.",
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Run independent kernel replay via `leanchecker -v` (default if no phase flag given).",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Run all three phases in order: --build, --audit, and --replay.",
    )
    parser.add_argument(
        "--targets",
        nargs="+",
        default=None,
        help="Optional subset of targets/prefixes to run (e.g. Warmup Conjectures.DysonSix).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(3, max(1, os.cpu_count() or 1)),
        help="Number of concurrent worker processes for --audit and --replay (default: min(3, cpu_count)).",
    )
    parser.add_argument(
        "--threads-per-job",
        type=int,
        default=1,
        help="LEAN_NUM_THREADS per worker process to bound peak RAM (default: 1).",
    )
    parser.add_argument(
        "--memory-mb",
        type=int,
        default=6144,
        help="Max Lean heap (-M) in MiB per Conjectures audit worker (default: 6144).",
    )
    parser.add_argument(
        "--audit-batch-size",
        type=int,
        default=32,
        help="Max modules per --audit batch (default: 32).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=1800,
        help="Per-batch/per-target timeout in seconds (default: 1800).",
    )
    args = parser.parse_args()

    lean_dir = args.repo / "lean"
    expected_modules, conj_targets = discover_targets(lean_dir)

    if args.targets:
        selected_modules, selected_conj_targets = filter_subset(
            expected_modules, conj_targets, args.targets
        )
        print(
            f"[subset mode] Selected {len(selected_modules)}/{len(expected_modules)} module(s) "
            f"for targets: {args.targets}",
            flush=True,
        )
    else:
        selected_modules = expected_modules
        selected_conj_targets = conj_targets

    audit_batch_size = max(1, args.audit_batch_size)
    if args.list:
        has_warmup, audit_batches = build_audit_batches(selected_modules, audit_batch_size)
        print(
            f"Discovered {len(selected_modules)} module(s): "
            f"{(1 if has_warmup else 0) + len(audit_batches)} audit batch(es), "
            f"{(1 if has_warmup else 0) + len(selected_conj_targets)} replay target(s)"
        )
        print("Audit batches:")
        if has_warmup:
            print("  - Warmup (1 module)")
        for label, mods in audit_batches:
            print(f"  - {label} ({len(mods)} module(s))")
        print(f"Replay targets ({(1 if has_warmup else 0) + len(selected_conj_targets)} total):")
        if has_warmup:
            print("  - Warmup (1 module)")
        for target, count in selected_conj_targets[:25]:
            print(f"  - {target} ({count} module(s))")
        if len(selected_conj_targets) > 25:
            print(f"  ... ({len(selected_conj_targets) - 25} more replay targets)")
        return 0

    do_build = args.all or args.build
    do_audit = args.all or args.audit
    do_replay = args.all or args.replay or not (args.build or args.audit)

    if shutil.which("lake") is None:
        print("ERROR: `lake` not found on PATH", file=sys.stderr)
        return 1

    jobs = max(1, args.jobs)
    threads_per_job = max(1, args.threads_per_job)
    memory_mb = max(1024, args.memory_mb)
    timeout_sec = max(1, args.timeout)

    if do_build:
        rc = run_build_phase(lean_dir, selected_modules, timeout_sec=timeout_sec)
        if rc != 0:
            return rc

    if do_audit:
        rc = run_audit_phase(
            lean_dir,
            selected_modules,
            jobs=jobs,
            threads_per_job=threads_per_job,
            memory_mb=memory_mb,
            audit_batch_size=audit_batch_size,
            timeout_sec=timeout_sec,
        )
        if rc != 0:
            return rc

    if do_replay:
        rc = run_replay_phase(
            lean_dir,
            selected_modules,
            selected_conj_targets,
            jobs=jobs,
            threads_per_job=threads_per_job,
            timeout_sec=timeout_sec,
        )
        if rc != 0:
            return rc

    return 0


if __name__ == "__main__":
    sys.exit(main())
