#!/usr/bin/env python3
"""Check the Q6.3 construction with integer arithmetic. Run: python3 verify.py

Enumerate only on a 15-vertex block. See PROOF.md for the counting argument
that lifts the two exhaustive block checks to arbitrary disjoint forts.
"""

from itertools import combinations


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def mask(xs):
    return sum(1 << x for x in set(xs))


def bits(m):
    while m:
        yield (m & -m).bit_length() - 1
        m &= m - 1


def edge(nbr, i, j):
    check(i != j, "loop")
    nbr[i] |= 1 << j
    nbr[j] |= 1 << i


def path(nbr, *vs):
    for i, j in zip(vs, vs[1:]):
        edge(nbr, i, j)


def fort(nbr, f):
    return f != 0 and all(
        (f >> i) & 1 or (n & f).bit_count() != 1 for i, n in enumerate(nbr)
    )


def closure(nbr, blue):
    while True:
        old = blue
        for i in bits(blue):
            white = nbr[i] & ~blue
            if white.bit_count() == 1:
                blue |= white
        if blue == old:
            return blue


a, x1, x2, x3, x4, x5, c, b, y5, y4, y3, y2, y1, p, q = range(15)
K = [0] * 15
path(K, p, a, b, q)
path(K, a, c, b)
path(K, a, x1, x2, x3, x4, x5, c)
path(K, b, y1, y2, y3, y4, y5, c)
S = {x1, x2, x4, y4, y2, y1, p, q}
C = {x3, b, y4}
T = mask([a, b, x3, y3])
marks = [
    mask([a, x2, x4, x5, p, q]),
    mask([b, y2, y4, y5, p, q]),
    mask([x1, x3, x5, c, y4, y2, y1]),
    mask([x1, x2, x4, c, y5, y3, y1]),
]


def local():
    fs = [f for f in range(1, 1 << 15) if fort(K, f)]
    check(all(f & r for f, r in combinations(fs, 2)), "disjoint K forts")
    check(closure(K, mask([p, x1])) == (1 << 15) - 1, "K forcing set")
    ext = K + [0]
    for v in S:
        edge(ext, v, 15)
    bad = [f for f in fs if not (closure(ext, f) >> 15)]
    check(len(bad) == 18, "exception count")
    check(all((f & mask(C)).bit_count() == 1 for f in bad), "barrier")
    print(f"PASS: {len(fs)} forts of K; intersecting; {len(bad)} exceptions, all meet C once")


def build(t):
    # 0 = hub; 1,2 = tips; gate i, leaf i; two copies per gate
    n = 3 + 64 * t
    g = [0] * n
    path(g, 1, 0, 2)
    start = {1}
    pair = mask([1, 2])
    packing = [pair, pair]  # each list entry represents weight 1/2
    matching = [pair]
    for j in range(t):
        l = 3 + 4 * j
        path(g, l, l + 1, l + 2, l + 3)
        start.add(l)
        for i in (2 * j, 2 * j + 1):
            z = l + 1 + i % 2
            field = mask([l, z, l + 3])
            for k in range(2):
                off = 3 + 4 * t + 15 * (2 * i + k)
                for v in range(15):
                    g[off + v] = K[v] << off
                for v in S:
                    edge(g, z, off + v)
                for v in C:
                    edge(g, 0, off + v)
                start.update([off + p, off + x1])
                field |= T << off
                packing.extend(m << off for m in marks)
                matching.append(marks[0] << off)
            packing.append(field)
    return g, mask(start), packing, matching


def certify(t, g, start, packing, matching):
    n = 64 * t + 3
    z = 9 * t + 1
    check(len(g) == n and all(
        i != j and (g[j] >> i) & 1 for i, row in enumerate(g) for j in bits(row)
    ), "graph")
    reached = 1
    while True:
        old = reached
        for i in bits(reached):
            reached |= g[i]
        if reached == old:
            break
    check(reached == (1 << n) - 1, "connected")
    check(start.bit_count() == z and closure(g, start) == (1 << n) - 1, "forcing")
    check(len(packing) == 2 * z and all(fort(g, f) for f in packing), "half forts")
    check(all(sum((f >> i) & 1 for f in packing) <= 2 for i in range(n)), "capacity")
    check(len(matching) == 4 * t + 1 and all(fort(g, f) for f in matching)
          and all(not (f & r) for f, r in combinations(matching, 2)), "matching")


if __name__ == "__main__":
    local()
    for t in (2, 3, 10):
        g, start, packing, matching = build(t)
        certify(t, g, start, packing, matching)
        print(f"PASS: t={t}, order {len(g)}, forcing and fractional packing "
              f"{len(packing)//2}, matching {len(matching)}")
    packing[-1] ^= 1  # insert the hub; outside tips now see it alone
    try:
        certify(t, g, start, packing, matching)
    except ValueError as exc:
        check(str(exc) == "half forts", "wrong reason for rejection")
        print("PASS: corrupted witness rejected")
    else:
        raise RuntimeError("mutation went undetected")
