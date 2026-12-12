#!/usr/bin/env python3
"""Bell–Skandera: exact finite checks for PROOF.md, standard library only."""
from fractions import Fraction as F
from math import comb, prod


def require(test, *where):
    if not test:
        raise AssertionError(where)


def newton_certificate(degree, value, *where):
    # For polynomial value(n) of degree <= degree, the initial forward
    # differences are the coefficients in the binom(n,j) basis.
    row = [value(n) for n in range(degree + 2)]
    for j in range(degree + 1):
        require(row[0] >= 0, *where, j, row)
        row = [y - x for x, y in zip(row, row[1:])]
    require(row == [0], *where, "degree", row)


def margin(d, p):
    # Clear [2(d-1)]^p and the product of l+i in the r0 check.
    l = d - p
    num, den = 3*d - 4, 2*(d - 1)
    delta = F(3, 4) if p == 2 else 1
    return (3*(d-1)*num**(p-1)*prod(l+i for i in range(1, p+1))
            - prod(l*num + (i+delta)*den for i in range(1, p+1)))


def deficit_margin(p, l):
    a = comb(p+l, p)
    bound = F(3, 10) if l == 2 else F(1, 3)
    loss = 0
    for i in range(1, p+1):
        n = i + i*l//(p+1)
        loss += comb(n, i) - F(p+1, l)*comb(n, i+1)
    return bound*a - loss


def endpoint(p, l, r):
    # Product T (delta = 1) versus H, squared.
    T = prod((l*r+i+1)/(l+i) for i in range(1, p+1))
    require(T**2 <= h2(p, l, r), "endpoint", p, l, r)


def h2(p, l, r):
    return r**(2*p)*(F(5)/(1+r)**2)**(p+l)


def analytic_checks():
    for p in (2, 3):
        newton_certificate(2*p, lambda n: margin(13+n, p), "trace", p)
    for l in range(2, 7):
        first = 22 if l == 2 else 13-l
        for base in range(first, first+l):
            newton_certificate(l, lambda n: deficit_margin(base+l*n, l),
                               "deficit", base, l)
    for l in range(1, 10):
        p = 13-l
        endpoint(p, l, F(6, 5))
        T = prod((l*F(6, 5)+i+1)/(l+i) for i in range(1, p+1))
        require(T <= F(3, 2)*F(6, 5)**(p-1), "trace endpoint", l)
    for p, l, r in [(21, 3, F(21, 25)), (22, 2, F(19, 20)), (22, 1, F(1))]:
        endpoint(p, l, r)
        # T/H decreases on stepping p to p+1 iff step(p) <= 0.
        def step(k):
            return ((l*r+k+2)*(1+r))**2 - 5*(r*(l+k+1))**2
        require(step(p) <= 0, "upper step", p, l)
        if l == 3:
            require(step(p-1) >= 0, "lower step", p, l)
    for r in (F(5, 6), F(19, 20)):
        require(5*r**2 > (1+r)**2 and (1-r)**2*h2(22, 2, r) >= F(9, 100),
                "small ratio", r)


def raising(m, p):
    # Greedy canonical expansion, searching each top index from below.
    k = 0
    prev = None
    for i in range(p, 0, -1):
        if not m:
            break
        n = i
        while comb(n+1, i) <= m:
            n += 1
        require(prev is None or n < prev, "digits")
        prev = n
        k += comb(n, i+1)
        m -= comb(n, i)
    require(m == 0, "expansion")
    return k


def increments(p, top):
    """Independent colex count: each p-set S is last among p-subsets
    of precisely min(S)-1 supersets of size p+1 on 1,2,...,top.
    Group S by its maximum, then recurse on the remaining p-1 entries.
    """
    for last in range(p, top+1):
        if p == 1:
            yield last-1
        else:
            yield from increments(p-1, last-1)


def check_row(p, l, m, k):
    b = F(m, comb(p+l, p))
    t = F((p+1)*(k+1), l*m)
    if b < t**p:
        return 0
    if b < F(3, 2)*t**(p-1):
        return 1
    require(b < F(6, 5)**p and b*b < h2(p, l, t), "unexcluded", p, l, m, k)
    return 2


def finite_checks():
    pairs = 0
    counts = [0, 0, 0]
    for p in range(2, 22):
        for l in range(1, max(2, 12-p)+1):
            pairs += 1
            u = 2*l if p <= 3 else (3*l+1)//2
            top = p+1+u
            lower = comb(p+l, p)
            m = k = 0
            for delta in increments(p, top):
                if lower <= m:
                    require(k == raising(m, p), "colex", p, l, m, k)
                    counts[check_row(p, l, m, k)] += 1
                m += 1
                k += delta
            require(m == comb(top, p) and k == comb(top, p+1), "layer", p, l)
    require(pairs == 76 and counts == [126713, 7802, 5320], "coverage", pairs, counts)
    return sum(counts)


def mutation_test():
    # The first four colex edges support one triangle. Lower K by one.
    # Also test a row requiring the H bound, lowering K by two.
    for p, l, m, k, error in [(2, 2, 6, 4, 4), (2, 1, 4, 1, 1), (4, 2, 21, 7, 2)]:
        require(raising(m, p) == k, "test count")
        check_row(p, l, m, k)
        try:
            check_row(p, l, m, k-error)
        except AssertionError:
            continue
        raise AssertionError("corrupted row accepted")


if __name__ == "__main__":
    analytic_checks()
    count = finite_checks()
    mutation_test()
    print(f"PASS: analytic certificates, {count} finite rows, mutations rejected")
