#!/usr/bin/env python3
"""Independent exhaustive check of the 36-vertex member. Python 3, no dependencies."""

from collections import Counter


def build(opposites):
    # 0..3 cores, 4..7 cycle subdividers, then four groups (r,a,a1,a2,b,b1,b2).
    adj = [set() for _ in range(36)]

    def edge(x, y):
        if x == y or y in adj[x]:
            raise ValueError("not simple")
        adj[x].add(y)
        adj[y].add(x)

    for x, y in opposites:
        edge(x, y)
    for i in range(4):
        s = 4 + i
        r = 8 + 7*i
        edge(i, s)
        edge((i + 1) % 4, s)
        edge(s, r)
        edge(r, r + 1)
        edge(r, r + 4)
        for x in range(r + 1, r + 4):
            for y in range(r + 4, r + 7):
                if (x, y) != (r + 1, r + 4):
                    edge(x, y)
    seen = {0}
    todo = [0]
    while todo:
        for y in adj[todo.pop()] - seen:
            seen.add(y)
            todo.append(y)
    if len(seen) != 36 or any(len(row) != 3 for row in adj):
        raise ValueError("not connected and cubic")
    return adj


def histogram(adj):
    # At the last assigned vertex of each two-edge path, forbid a constant triple.
    tests = [[] for _ in adj]
    for v, row in enumerate(adj):
        for x in row:
            for y in row:
                if x < y:
                    i, j, k = sorted((x, v, y))
                    tests[k].append((i, j))
    counts = Counter()
    c = []

    def search(n_black):
        if len(c) == len(adj):
            counts[n_black] += 1
            return
        for bit in (0, 1):
            if not any(c[i] == c[j] == bit for i, j in tests[len(c)]):
                c.append(bit)
                search(n_black + bit)
                c.pop()

    search(0)
    return dict(sorted(counts.items()))


def check(counts):
    if set(counts) != {16, 18, 20}:
        raise ValueError(f"wrong black spectrum: {counts}")


def main():
    counts = histogram(build([(0, 2), (1, 3)]))
    check(counts)
    print("G_2 valid colourings by black count:", counts)
    # A two-edge switch keeps simplicity, connectedness and degree three,
    # but now a lone black core can have a cycle neighbour as its mate.
    corrupted = histogram(build([(0, 1), (2, 3)]))
    try:
        check(corrupted)
    except ValueError:
        if not {17, 19} <= set(corrupted):
            raise
        print("Rejected switched matching:", corrupted)
    else:
        raise RuntimeError("negative control unexpectedly passed")


if __name__ == "__main__":
    main()
