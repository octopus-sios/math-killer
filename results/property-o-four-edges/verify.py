"""Run with python3 verify.py. No dependencies or numeric approximations."""

VERTICES = tuple(range(11))


def fan(x, y, z, a, b, c):
    return [
        (a, x, y, z), (x, y, z, b), (x, a, b, z),
        (x, b, a, c), (x, y, c, a), (c, y, z, a),
        (b, x, y, c), (b, c, y, z), (c, b, a, z),
    ]


def wing(x, y, z, a, b, c, d, e, f, g):
    return (fan(x, y, z, a, b, c) + fan(z, x, y, c, d, b)
            + fan(x, z, y, e, f, g))


def check_supports(edges):
    if len(edges) != 52 or len({frozenset(e) for e in edges}) != 52:
        raise ValueError("expected 52 edges on distinct supports")
    for e in edges:
        if len(e) != 4 or len(set(e)) != 4 or not set(e) <= set(VERTICES):
            raise ValueError(e)


def uncovered(edges):
    """Return an avoiding permutation, or None if there is none."""
    check_supports(edges)
    # Insert vertex k into each avoiding order of 0,...,k-1. The only
    # newly possible consistent edges are those with largest LABEL k.
    blocks = [[e for e in edges if max(e) == k] for k in VERTICES]

    def visit(order):
        k = len(order)
        if k == len(VERTICES):
            return order
        for i in range(k + 1):
            new = order[:i] + (k,) + order[i:]
            for a, b, c, d in blocks[k]:
                if new.index(a) < new.index(b) < new.index(c) < new.index(d):
                    break
            else:
                bad = visit(new)
                if bad is not None:
                    return bad
        return None

    return visit(())


def main():
    edges = list(dict.fromkeys(wing(0, 1, 2, 3, 4, 5, 6, 7, 8, 9)
                               + wing(1, 0, 3, 4, 6, 7, 8, 9, 10, 2)))
    bad = uncovered(edges)
    if bad is not None:
        raise AssertionError(("uncovered", bad))
    print("52 distinct supports on 11 vertices: Property O verified")

    # Transpose two entries, leaving every support and the edge count intact.
    mutated = edges.copy()
    mutated[mutated.index((3, 0, 1, 2))] = (0, 3, 1, 2)
    bad = uncovered(mutated)
    if bad is None or tuple(sorted(bad)) != VERTICES:
        raise AssertionError("failed negative control")
    if any(tuple(sorted(e, key=bad.index)) == e for e in mutated):
        raise AssertionError("invalid avoiding order")
    print("corrupted witness rejected; avoiding order:", bad)


if __name__ == "__main__":
    main()
