#!/usr/bin/env python3
"""Kourovka 20.50: compute the upper bound and verify its attainment.
Run python3 verify.py; no inputs, data files, or third-party modules.
See PROOF.md for why the finite computations suffice.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("run without -O")


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def subsets(x):
    """Nonempty subsets."""
    t = x
    while t:
        yield t
        t = (t - 1) & x


class Presentation:
    """Normal words are bitsets, in increasing order of indices.
    C[i,j] gives the correction on swapping j i to i j (i < j).
    All generators square to one. In a lifting step, bits >= n are
    temporarily central formal generators.
    """

    def __init__(self):
        self.w = [1] * 4
        self.C = {}
        self.defs = {}

    def boundary(self, d):
        return next((i for i, w in enumerate(self.w) if w > d), len(self.w))

    def prepare(self, c):
        self.n = len(self.w)
        self.low = (1 << self.boundary(c // 2)) - 1
        self.active = [0] * self.n
        for (i, j), v in self.C.items():
            if v:
                self.active[i] |= 1 << j

    def append(self, x, i):
        """Collect the normal word x followed by generator i."""
        moving = x & self.active[i]
        if not moving:
            return x ^ (1 << i)
        high = x & ~self.low
        if high:
            # The high suffix and all its corrections commute pairwise.
            out = self.append(x ^ high, i) ^ high
            for j in bits(moving & high):
                out ^= self.C[i, j]
            return out
        j = moving.bit_length() - 1
        suffix = x & (-2 << j)
        if suffix:
            return self.mul(self.append(x ^ suffix, i), suffix)
        front = self.append(x ^ (1 << j), i)
        return self.mul(self.append(front, j), self.C[i, j])

    def mul(self, x, y):
        for i in bits(y & self.low):
            x = self.append(x, i)
        return x ^ (y & ~self.low)

    def inv(self, x):
        out = x & ~self.low
        for i in reversed(list(bits(x & self.low))):
            out = self.append(out, i)
        return out

    def square(self, x):
        return self.mul(x, x)

    def pair(self, x, y):
        """Commutator when x,y are involutions."""
        return self.square(self.mul(x, y))

    def conjugate(self, x, y):
        return self.mul(self.mul(self.inv(y), x), y)

    def overlaps(self, bound):
        for i in range(self.n):
            for j in range(i, self.n):
                if self.w[i] + 2 * self.w[j] > bound:
                    break
                for k in range(j, self.n):
                    if self.w[i] + self.w[j] + self.w[k] > bound:
                        break
                    a = self.append(self.append(1 << k, j), i)
                    b = self.mul(1 << k, self.append(1 << j, i))
                    yield a ^ b

    def supports(self, bound, start=0, sparse=False):
        """All supports of weight <= bound. sparse: at most one weight-1 bit."""
        yield 0, 0
        for i in range(start, self.n):
            d = self.w[i]
            if d > bound:
                break
            j = max(i + 1, 4) if sparse else i + 1
            for x, w in self.supports(bound - d, j, sparse):
                yield x | (1 << i), w + d

    def letters(self, bound):
        for i, d in enumerate(self.w):
            if d > bound:
                break
            yield 1 << i, d

    def commute_rule(self, u, v, budget):
        # If u,v are commuting involutions, [u,t] and [v,t] commute.
        for z, d in self.letters(budget // 2):
            for f, _ in self.supports(budget - 2*d):
                t = self.conjugate(z, f)
                yield self.pair(self.pair(u, t), self.pair(v, t))

    def relations(self, c, exponent):
        if exponent:
            for x, _ in self.supports(c):
                yield self.square(self.square(x))
            return

        for i, j in combinations(range(self.n), 2):
            budget = c - 2 * (self.w[i] + self.w[j])
            if budget < 0:
                continue
            for f, _ in self.supports(budget):
                z = self.conjugate(1 << i, f)
                yield self.square(self.pair(z, 1 << j))

        for x, a in self.letters(c-4):
            for y, b in self.letters(c-2*a-2):
                k = self.pair(x, y)
                for z, d in self.letters(c-2*a-b-1):
                    if 2*(a+b+d) <= c:
                        yield self.square(self.pair(k, z))
                    t = self.pair(k, self.pair(x, z))
                    if t:
                        for u, e in ((x, a), (y, b), (z, d)):
                            yield from self.commute_rule(u, t, c-2*a-b-d-e)
                    if 2*a + 2*b + d + 2 <= c:
                        s = self.pair(self.pair(x, z), y)
                        yield from self.commute_rule(k, s, c-2*a-2*b-d)

    def extend(self, c, exponent=False):
        """Lift a class-(c-1) upper presentation to class c."""
        n = len(self.w)
        old = (1 << n) - 1
        tails = []
        for p in combinations(range(n), 2):
            i, j = p
            if self.w[i] + self.w[j] <= c and p not in self.defs:
                self.C[p] = self.C.get(p, 0) | (1 << (n + len(tails)))
                tails.append(p)
        self.prepare(c)
        rows = {}

        def reduce(v):
            out = v & old
            v ^= out
            while v:
                k = v.bit_length() - 1
                if k in rows:
                    v ^= rows[k]
                else:
                    out |= 1 << k
                    v ^= 1 << k
            return out

        def impose(v):
            assert not v & old
            while v:
                k = v.bit_length() - 1
                if k not in rows:
                    rows[k] = v
                    break
                v ^= rows[k]

        for v in self.overlaps(c):
            impose(v)
        self.C = {p: reduce(v) for p, v in self.C.items()}
        self.prepare(c)
        for v in self.relations(c, exponent):
            impose(v)

        # Change basis in the central layer to actual weight-c brackets.
        basis = {}

        def express(v, candidate=None):
            v = reduce(v) & ~old
            acc = 0
            while v:
                k = v.bit_length() - 1
                if k not in basis:
                    assert candidate is not None
                    j = len(self.w)
                    self.w.append(c)
                    self.defs[candidate] = j
                    basis[k] = (v, acc ^ (1 << j))
                    return 1 << j
                a, b = basis[k]
                v ^= a
                acc ^= b
            return acc

        for i, j in tails:
            if self.w[i] + self.w[j] == c:
                express(self.C[i, j], (i, j))
        assert len(rows) + len(basis) == len(tails)
        self.C = {p: (v & old) | express(v) for p, v in self.C.items()}
        self.C = {p: v for p, v in self.C.items() if v}
        self.prepare(c)
        return len(basis)

    def certify(self):
        c = max(self.w)
        self.prepare(c)
        assert self.w == sorted(self.w)
        assert self.w.count(1) == 4
        assert sorted(self.defs.values()) == list(range(4, self.n))
        for (i, j), v in self.C.items():
            assert 0 <= i < j < self.n and 0 < v < (1 << self.n)
            for k in bits(v):
                assert self.w[k] >= self.w[i] + self.w[j]
        for (i, j), k in self.defs.items():
            assert self.C[i, j] == 1 << k
            assert self.w[k] == self.w[i] + self.w[j]
        # Check ALL critical overlaps, not just those used while lifting.
        assert not any(self.overlaps(3*c)), "inconsistent overlap"


def insert(rows, v):
    while v:
        k = v.bit_length() - 1
        if k not in rows:
            rows[k] = v
            return
        v ^= rows[k]


def reduce_vector(poly, rows):
    """Polynomial with vector coefficients, modulo scalar row relations.
    Keys are column numbers. Each relation replaces its highest column
    by a sum of strictly lower columns.
    """
    for j in range(max(poly, default=-1), -1, -1):
        if j in rows:
            a = poly.pop(j, 0)
            if a:
                for k in bits(rows[j] ^ (1 << j)):
                    poly[k] = poly.get(k, 0) ^ a
    return {j: a for j, a in poly.items() if a}


class Law:
    def __init__(self, g):
        self.g = g
        self.c = max(g.w)
        # Monomial supports in one variable (one group element).
        self.V = sorted((w, x) for x, w in g.supports(self.c - 1, sparse=True))
        self.index = {x: i for i, (_, x) in enumerate(self.V)}
        self.rows = {}

    def leading_cases(self):
        """Fix all bits through the first nonzero layer, up to weight 3."""
        g = self.g
        for d in (1, 2, 3):
            start = g.boundary(d - 1)
            end = g.boundary(d)
            cutoff = 1 << g.boundary(2*d)
            for x in range(1 << start, 1 << end, 1 << start):
                if not g.square(x) % cutoff:
                    yield (1 << end) - 1, x
        yield (1 << g.boundary(3)) - 1, 0

    def ideal(self):
        """Construct valid linear relations among monomial values at x^2=1."""
        g = self.g
        Q = [[] for _ in range(g.n)]
        coeff = {}
        for w, x in self.V:
            a = g.square(x)
            for u in subsets(x):
                if u != x:
                    a ^= coeff[u]
            coeff[x] = a
            for i in bits(a):
                assert w <= g.w[i]
                if g.w[i] < self.c:
                    Q[i].append(x)

        for i, equation in enumerate(Q):
            if not equation:
                continue
            for w, y in self.V:
                if w + g.w[i] >= self.c:
                    break
                row = 0
                for x in equation:
                    z = x | y
                    if (z & 15).bit_count() <= 1:
                        row ^= 1 << self.index[z]
                insert(self.rows, row)

    def commutator(self):
        """Vector of coordinate polynomials of [x,y]^2 on sparse inputs."""
        g = self.g
        V = self.V
        M = {}
        for i, (w, x) in enumerate(V):
            if not x or w >= self.c:
                continue
            for j in range(1, len(V)):
                d, y = V[j]
                if d + w > self.c:
                    break
                # Orientation matters away from involutions!
                a = g.square(g.mul(g.inv(g.mul(y, x)), g.mul(x, y)))
                for u in subsets(x):
                    for v in subsets(y):
                        if (u, v) != (x, y):
                            a ^= M.get((self.index[u], self.index[v]), 0)
                if a:
                    M[i, j] = a
        return M

    def specialize(self, mask, value, polys):
        """Restrict the residual polynomials to a particular leading case."""
        def project(j):
            x = self.V[j][1]
            return None if x & mask & ~value else self.index[x & ~mask]

        def restrict(poly):
            out = {}
            for j, a in poly.items():
                k = project(j)
                if k is not None:
                    out[k] = out.get(k, 0) ^ a
            return out

        rows = {}
        for v in self.rows.values():
            eq = 0
            for j in bits(v):
                k = project(j)
                if k is not None:
                    eq ^= 1 << k
            insert(rows, eq)

        for poly in polys:
            assert not reduce_vector(restrict(poly), rows)

    def verify(self):
        cases = list(self.leading_cases())
        # Justifies restricting to sparse supports before any polynomial work.
        assert [x for mask, x in cases if mask == 15] == [1, 2, 4, 8]
        assert len(cases) == 23
        self.ideal()
        M = self.commutator()
        for _ in range(2):
            rows = {}
            for (i, j), a in M.items():
                rows.setdefault(i, {})[j] = a
            M = {(j, i): a for i, row in rows.items()
                 for j, a in reduce_vector(row, self.rows).items()}
        print(f"After polynomial reduction: {len(M)} terms")
        # Split the residual polynomial by the argument of higher weight.
        rows = {}
        for (i, j), a in M.items():
            assert M.get((j, i)) == a
            assert (self.V[i][0] == 7) != (self.V[j][0] == 7)
            if self.V[j][0] == 7:
                rows.setdefault(i, {})[j] = a
        for mask, value in cases:
            self.specialize(mask, value, rows.values())
        print(f"All {len(cases)} leading cases passed")


def mutation(g):
    assert (0, 4) not in g.C
    g.C[0, 4] = 1 << 10
    try:
        g.certify()
    except AssertionError as error:
        assert str(error) == "inconsistent overlap"
    else:
        raise AssertionError("corrupted witness passed")
    del g.C[0, 4]
    print("Corrupted presentation rejected")


def compute(layers, exponent=False):
    g = Presentation()
    assert layers[0] == 4 and layers[-1] == 0
    for c, expected in enumerate(layers[1:], 2):
        actual = g.extend(c, exponent)
        assert actual == expected, (c, actual, expected)
        print(f"Class {c}: +{actual}, total {g.n}", flush=True)
    g.certify()
    return g


if __name__ == "__main__":
    print("Exponent-four comparison")
    group = compute([4, 6, 8, 13, 7, 0], exponent=True)
    for word, _ in group.supports(max(group.w)):
        assert not group.square(group.square(word))
    print("Involution law")
    group = compute([4, 6, 8, 18, 24, 44, 60, 60, 32, 12, 0])
    Law(group).verify()
    mutation(group)
    print("Verified: log2 orders 38 (exponent four) and 268 (involution law)")
