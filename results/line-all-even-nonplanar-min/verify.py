#!/usr/bin/env python3
"""Check both constructions by enumerating actual lines, using integers only."""

from collections import Counter
from itertools import combinations
from math import gcd


def points(d):
    # The cycle 0 -> 1 -> 2 -> 0; in four dimensions all three beat 3.
    def e(i):
        return tuple(int(k == i) for k in range(d))

    def scale(a, v):
        return tuple(a * x for x in v)

    out = [scale(a, e(i)) for i in range(d) for a in (-4, 4)]
    for i, j in combinations(range(d), 2):
        if (i, j) == (0, 2):
            i, j = j, i
        for sign in (-1, 1):
            root = tuple(x + sign * y for x, y in zip(e(i), e(j)))
            out.extend(scale(a, root) for a in (-4, -1, 1, 2, 4))
    return out


def direction(p, q):
    v = [x - y for x, y in zip(p, q)]
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)


def occupied(ps, u):
    j = next(i for i, x in enumerate(u) if x)
    return len({tuple(u[j] * x - p[j] * y for x, y in zip(p, u)) for p in ps})


def histogram(ps):
    directions = {direction(p, q) for p, q in combinations(ps, 2)}
    return Counter(occupied(ps, u) for u in directions)


def check(d, n, expected):
    ps = points(d)
    if len(set(ps)) != len(ps) or len(ps) != n or n % 2:
        raise ValueError("cardinality")
    for j in range(d):
        for a in (-4, 4):
            if tuple(a if i == j else 0 for i in range(d)) not in ps:
                raise ValueError("missing affine spanning points")
    hist = histogram(ps)
    if any(m % 2 for m in hist) or hist != expected:
        raise ValueError(hist)
    print(f"R^{d}: {n} points, {sum(hist.values())} directions, {dict(sorted(hist.items()))}")

    # Negative control: preserve cardinality and the spanning points.
    ps[-1] = tuple(range(11, 11 + d))
    if len(set(ps)) != n or not any(m % 2 for m in histogram(ps)):
        raise ValueError("mutated set should have an odd secant direction")
    print("Mutation rejected by the parity test.")


if __name__ == "__main__":
    check(3, 36, {20: 6, 22: 3, 28: 12, 30: 4, 32: 12, 34: 120})
    check(4, 68, {42: 9, 44: 3, 46: 1, 48: 3, 54: 6,
                  56: 2, 60: 48, 62: 16, 64: 24, 66: 504})
