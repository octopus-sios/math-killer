"""Finite-window certificate checker. Run with Python 3.10+; no dependencies."""

from functools import cache
from itertools import combinations, groupby, permutations, product
import json
from math import comb, lcm
from pathlib import Path


N = 47
M = 8
DATA = Path(__file__).with_name("data") / "forms.json"
MULT = lcm(*(comb(N - M + j, j) for j in range(4)))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def edges(n):
    return [(u, v) for u in range(n) for v in range(u)]


def code(g, vertices):
    # Append triangle bits in row order, most significant bit first.
    val = 0
    for i, u in enumerate(vertices):
        for v in vertices[:i]:
            val = (val << 1) | ((g[u] >> v) & 1)
    return val


def decode(val, n):
    require(type(val) is int and 0 <= val < 1 << comb(n, 2), "bad flag code")
    g = [0] * n
    for u, v in reversed(edges(n)):
        if val & 1:
            g[u] |= 1 << v
            g[v] |= 1 << u
        val >>= 1
    return tuple(g)


def canonical(g):
    degree = lambda i: g[i].bit_count()
    cells = groupby(sorted(range(len(g)), key=degree), key=degree)
    orders = product(*(permutations(c) for _, c in cells))
    return min(code(g, sum(order, ())) for order in orders)


def mask(vertices):
    return sum(1 << v for v in vertices)


def extend(g):
    # Keep exactly the rows that make no regular six through the new vertex.
    n = len(g)
    forbidden = []
    for five in combinations(range(n), 5):
        s = mask(five)
        deg = [(g[v] & s).bit_count() for v in five]
        for d in range(6):
            if all(x == d or x == d - 1 for x in deg):
                a = mask(v for v, x in zip(five, deg) if x == d - 1)
                if a.bit_count() == d:
                    forbidden.append((s, a))
    for row in range(1 << n):
        if all(row & s != a for s, a in forbidden):
            yield tuple(r | (((row >> i) & 1) << n) for i, r in enumerate(g)) + (row,)


def windows():
    layer = {0: ()}
    for size in range(1, M + 1):
        layer = {canonical(h): h for g in layer.values() for h in extend(g)}
        print(f"order {size}: {len(layer)} classes", flush=True)
    for idx, g in layer.items():
        comp = tuple((1 << M) - 1 ^ (1 << i) ^ r for i, r in enumerate(g))
        if idx <= canonical(comp):
            yield g, comp


def tables(data):
    # A flag label is its vector of values in every form, invariant under
    # permuting the root and tail separately. Unlisted patterns get zero.
    tables = {}
    for block in data:
        k, flags, forms = (block[key] for key in ("root", "flags", "forms"))
        require(k in (2, 4), "bad root size")
        require(all(len(row) == len(flags) and all(type(x) is int for x in row)
                    for row in forms), "bad form")
        e = (M - k) // 2
        n = k + e
        size = 1 << comb(n, 2)
        index, gram = tables.setdefault(k, ([0] * size, [[0]]))
        base = len(gram)
        for row in gram:
            row.extend([0] * len(flags))
        vecs = [tuple(row[i] for row in forms) for i in range(len(flags))]
        for i, (f, v) in enumerate(zip(flags, vecs), base):
            gram.append([0] * base + [sum(x * y for x, y in zip(v, w)) for w in vecs])
            g = decode(f, n)
            for a in permutations(range(k)):
                for b in permutations(range(k, n)):
                    c = code(g, a + b)
                    require(index[c] in (0, i), "overlapping flag orbits")
                    index[c] = i
    return tables


@cache
def schedule(k):
    e = (M - k) // 2
    tails = list(combinations(range(2 * e), e))
    pairs = [[] for _ in range(e + 1)]
    for i, a in enumerate(tails):
        for j, b in enumerate(tails[:i + 1]):
            pairs[len(set(a) & set(b))].append((i, j))
    weights = [(1 if s == e else 2) * (MULT // comb(N - M + s, s))
               for s in range(e + 1)]
    roots = [(r, tuple(i for i in range(M) if i not in r))
             for r in combinations(range(M), k)]
    return tails, pairs, weights, roots


def score(g, tables):
    total = 0
    for k, (index, gram) in tables.items():
        tails, pairs, weights, roots = schedule(k)
        sums = [0] * len(weights)
        for root, rest in roots:
            start = code(g, root)
            rows = [g[v] for v in rest]
            to_root = [sum(((r >> v) & 1) << (k - 1 - i)
                           for i, v in enumerate(root)) for r in rows]
            ids = []
            for t in tails:
                c = start
                for j, v in enumerate(t):
                    c = (c << k) | to_root[v]
                    for u in t[:j]:
                        c = (c << 1) | ((rows[v] >> rest[u]) & 1)
                ids.append(index[c])
            for s, terms in enumerate(pairs):
                sums[s] += sum(gram[ids[i]][ids[j]] for i, j in terms)
        total += sum(x * w for x, w in zip(sums, weights))
    return total


def check(pair, t):
    val = sum(score(g, t) for g in pair)
    require(val < 0, f"nonnegative score {val} at {pair[0]}")
    return val


def main():
    data = json.loads(DATA.read_text())
    t = tables(data)
    scores = []
    first = None
    for pair in windows():
        if first is None:
            first = pair
        scores.append(check(pair, t))
    require(len(scores) == 5240, "wrong window count")
    print(f"{len(scores)} complement representatives, maximum {max(scores)}")
    # Add a corrupted form concentrated on an orbit present in the first window.
    for block in data:
        k = block["root"]
        e = (M - k) // 2
        for g in first:
            f = code(g, tuple(range(k + e)))
            for i, label in enumerate(block["flags"]):
                h = decode(label, k + e)
                if any(code(h, a + b) == f for a in permutations(range(k))
                       for b in permutations(range(k, k + e))):
                    row = [0] * len(block["flags"])
                    row[i] = abs(scores[0]) + 1
                    block["forms"].append(row)
                    bad = tables(data)
                    try:
                        check(first, bad)
                    except ValueError as exc:
                        require("nonnegative score" in str(exc), "unexpected error")
                        print("corruption rejected")
                        return
                    raise ValueError("corruption accepted")
    raise ValueError("no mutation tested")


if __name__ == "__main__":
    main()
