#!/usr/bin/env python3
"""Independent finite block checks for degree-monotone saturation at five.

Run: python3 results/degree-monotone-saturation-five/verify.py
All sizes, edge counts and degree comparisons use integers.
"""

BLOCKS = {
    'four': (4, 6, (
        (0, 1), (0, 2), (0, 3),
        (1, 2), (1, 3),
        (2, 3),
    )),
    'ladder': (6, 7, (
        (0, 1), (0, 2), (0, 4),
        (1, 3), (1, 5),
        (2, 3),
        (4, 5),
    )),
    'seven': (7, 9, (
        (0, 1), (0, 2), (0, 3),
        (1, 4), (1, 5),
        (2, 4), (2, 6),
        (3, 5), (3, 6),
    )),
    'eight': (8, 11, (
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 2), (1, 5),
        (2, 6),
        (3, 5), (3, 7),
        (4, 6), (4, 7),
    )),
    'nine': (9, 12, (
        (0, 1), (0, 2), (0, 6),
        (1, 2), (1, 7),
        (2, 8),
        (3, 4), (3, 5), (3, 6),
        (4, 5), (4, 7),
        (5, 8),
    )),
    'special': (9, 11, (
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 5), (1, 7),
        (2, 6), (2, 8),
        (3, 4),
        (5, 6),
        (7, 8),
    )),
    'eleven': (11, 14, (
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 5), (1, 6),
        (2, 5), (2, 6),
        (3, 7), (3, 9),
        (4, 8), (4, 10),
        (7, 8),
        (9, 10),
    )),
    'five': (5, 9, (
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
    )),
}


def has_five(adj):
    def extend(path):
        if len(path) == 5:
            return True
        x = path[-1]
        return any(extend(path + [y]) for y in adj[x]
                   if y not in path and len(adj[x]) <= len(adj[y]))

    return any(extend([x]) for x in range(len(adj)))


def check(n, m, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        if not (0 <= x < y < n) or y in adj[x]:
            raise ValueError(f"invalid edge {x}, {y}")
        adj[x].add(y)
        adj[y].add(x)
    if sum(map(len, adj)) != 2 * m:
        raise ValueError("wrong edge count")
    if has_five(adj):
        raise ValueError("already has a five")
    for x in range(n):
        for y in range(x):
            if y in adj[x]:
                continue
            adj[x].add(y)
            adj[y].add(x)
            if not has_five(adj):
                raise ValueError(f"insertion {x}, {y} fails")
            adj[x].remove(y)
            adj[y].remove(x)


def order_five():
    """All 2^10 labeled graphs, without the Lean symmetry reduction."""
    pairs = [(x, y) for x in range(5) for y in range(x + 1, 5)]
    counts = [0] * 11
    for mask in range(1 << len(pairs)):
        edges = [pair for i, pair in enumerate(pairs) if mask & (1 << i)]
        try:
            check(5, len(edges), edges)
        except ValueError:
            continue
        counts[len(edges)] += 1
    if counts != [0] * 9 + [10, 0]:
        raise RuntimeError(f"unexpected order-five counts: {counts}")
    print("order five: exactly the ten labeled K5 minus one edge")


def main():
    order_five()
    a, b, ladder = BLOCKS['ladder']
    for name, (n, m, edges) in BLOCKS.items():
        check(n, m, edges)
        if name not in ('special', 'five'):
            paired = ladder + tuple((a + x, a + y) for x, y in edges)
            check(a + n, b + m, paired)
            print(f"{name}: internal and with ladder OK")
        else:
            print(f"{name}: internal OK")
    # Replace a ladder rung by a nonedge, keeping n and m fixed.
    broken = tuple(e for e in ladder if e != (0, 1)) + ((0, 3),)
    try:
        check(a, b, broken)
    except ValueError as exc:
        print(f"mutation rejected: {exc}")
    else:
        raise RuntimeError("mutation passed")


if __name__ == "__main__":
    main()
