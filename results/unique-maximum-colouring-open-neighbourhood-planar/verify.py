#!/usr/bin/env python3
"""Check the FLRS counterexample, with no solver or third-party dependency."""
from argparse import ArgumentParser
from gzip import open as gzopen
from itertools import combinations
import json
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def instance():
    adj, colors = [], []

    def vertex(color=1):
        adj.append(set())
        colors.append(color)
        return len(adj) - 1

    def edge(x, y):
        require(x != y and y not in adj[x], "loop or duplicate edge")
        adj[x].add(y)
        adj[y].add(x)

    def test(x, y, color=1):
        w = vertex(color)
        edge(w, x)
        edge(w, y)
        return w

    for i in range(8):
        vertex(2 + i % 4)
    for i, j in combinations(range(8), 2):
        if j - i <= 3:
            edge(i, j)
            test(i, j, 6 if j == i + 1 and i % 2 == 0 else 1)
    for root in range(8):
        for _ in range(2):
            sites = [vertex() for _ in range(7)]
            for v in sites:
                edge(root, v)
                test(root, v)
            for triangle in [(0, 1, 2), (0, 3, 4), (1, 5, 6)]:
                for i, j in combinations(triangle, 2):
                    x, y = sites[i], sites[j]
                    edge(x, y)
                    tip = test(x, y)
                    edge(root, tip)
    return [sorted(s) for s in adj], colors


def check_coloring(adj, colors, k):
    require(len(colors) == len(adj), "wrong colouring length")
    require(all(type(x) is int and 1 <= x <= k for x in colors), "colour out of range")
    for v, neighbors in enumerate(adj):
        seen = [colors[w] for w in neighbors]
        require(seen and seen.count(max(seen)) == 1, f"bad neighbourhood at {v}")


def check_embedding(adj, rotation):
    n = len(adj)
    require(len(rotation) == n, "wrong number of rotations")
    successor = {}
    for v, row in enumerate(rotation):
        require(row and all(type(w) is int for w in row) and sorted(row) == adj[v],
                f"rotation mismatch at {v}")
        for i, w in enumerate(row):
            successor[w, v] = (v, row[(i + 1) % len(row)])
    visited, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in visited:
                visited.add(w)
                stack.append(w)
    require(len(visited) == n, "disconnected graph")
    darts = set(successor)
    require(set(successor.values()) == darts, "face successor not a permutation")
    edges = len(darts) // 2
    faces = 0
    while darts:
        start = next(iter(darts))
        current = start
        while current in darts:
            darts.remove(current)
            current = successor[current]
        require(current == start, "face failed to close")
        faces += 1
    require(n - edges + faces == 2, "rotation is not spherical")
    return edges, faces


def encode(adj, k):
    n = len(adj)
    m = n * k
    clauses = []

    def x(v, i):
        return v * k + i

    for v in range(n):
        clauses.append([x(v, i) for i in range(1, k + 1)])
        clauses.extend([-x(v, i), -x(v, j)] for i, j in combinations(range(1, k + 1), 2))
    for neighbors in adj:
        if not neighbors:
            clauses.append([])
            continue
        if len(neighbors) == 1:
            continue
        if len(neighbors) == 2:
            v, w = neighbors
            clauses.extend([-x(v, i), -x(w, i)] for i in range(1, k + 1))
            continue
        # With at least two neighbours the maximum cannot be 1.
        clauses.append([x(v, i) for v in neighbors for i in range(2, k + 1)])
        for i in range(2, k + 1):
            tail = []
            if i < k:
                m += 1
                tail = [m]
                # A true gate must be witnessed by some larger colour.
                clauses.append([-m] + [x(v, j) for v in neighbors for j in range(i + 1, k + 1)])
            clauses.extend([-x(v, i), -x(w, i)] + tail for v, w in combinations(neighbors, 2))
    return m, clauses


def rup(clause, hints, database):
    """Under the negated clause, each hint must propagate a unit or conflict."""
    true = {-lit for lit in clause}
    require(not any(-lit in true for lit in true), "tautological proof clause")
    for pos, hint in enumerate(hints):
        require(hint in database, "unknown or deleted hint")
        remaining = None
        for lit in database[hint]:
            require(lit not in true, "satisfied hint")
            if -lit not in true:
                require(remaining is None or remaining == lit, "non-unit hint")
                remaining = lit
        if remaining is None:
            require(pos + 1 == len(hints), "unused hints after conflict")
            return
        true.add(remaining)
    raise Invalid("RUP chain did not reach a conflict")


def check_lrat(variables, clauses, lines):
    """The bundled LRAT uses the RUP fragment; reject RAT or unhinted steps."""
    database = dict(enumerate(clauses, 1))
    last = len(clauses)
    count = 0
    empty = False
    for line in lines:
        parts = line.split()
        if not parts:
            continue
        if parts[1] == "d":
            require(parts[-1] == "0", "unterminated deletion")
            for token in parts[2:-1]:
                database.pop(int(token), None)
            continue
        idx, *values = map(int, parts)
        require(idx > last, "non-increasing proof IDs")
        last = idx
        cut = values.index(0)
        clause, hints = values[:cut], values[cut + 1:-1]
        require(values[-1] == 0 and all(0 < abs(v) <= variables for v in clause),
                "malformed proof line")
        require(all(h > 0 for h in hints), "unsupported hint")
        rup(clause, hints, database)
        database[idx] = clause
        count += 1
        empty = empty or not clause
    require(empty, "no empty clause")
    return count


def rejected(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return
    raise Invalid("mutation was accepted")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--dimacs", type=Path, help="also write the five-colour CNF")
    opt = parser.parse_args()
    adj, colors = instance()
    rotation = json.loads((DATA / "rotation.json").read_text())
    edges, faces = check_embedding(adj, rotation)
    require((len(adj), edges, faces) == (394, 966, 574), "wrong graph parameters")
    check_coloring(adj, colors, 6)
    variables, clauses = encode(adj, 5)
    if opt.dimacs:
        with opt.dimacs.open("w", encoding="ascii") as out:
            print("p cnf", variables, len(clauses), file=out)
            for clause in clauses:
                print(*clause, 0, file=out)
    with gzopen(DATA / "five.lrat.gz", "rt", encoding="ascii") as proof:
        count = check_lrat(variables, clauses, proof)

    # Break a backbone equality test, a rotation, and the empty-clause derivation.
    bad = colors[:]
    bad[1] = bad[0]
    rejected(check_coloring, adj, bad, 6)
    bad = [row[:] for row in rotation]
    bad[0].pop()
    rejected(check_embedding, adj, bad)
    rejected(rup, [], [1], {1: clauses[0]})
    print(f"Sphere: V=394, E={edges}, F={faces}; six-colouring checked.")
    print(f"Five colours: UNSAT ({variables} variables, {len(clauses)} clauses, {count} RUP additions).")
    print("All three mutations rejected.")


if __name__ == "__main__":
    main()

