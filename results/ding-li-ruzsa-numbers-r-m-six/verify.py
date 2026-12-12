"""Exact finite checks for the Lean proof (run with Python 3, no dependencies).

These recheck the elementary prime ladder and the middle-digit table, not
the quantified proof. Optional argument: construct and test a sample basis.
"""

from math import isqrt
from sys import argv

PRIMES = (
    11, 13, 17, 23, 31, 43, 59, 83, 113, 157, 211, 293, 409, 577, 811,
    1129, 1583, 2237, 3163, 4463, 6311, 8923, 12619, 17839, 25219, 35617,
    50363, 71209, 100703, 142403, 201359, 284759, 402697,
)
# Ding–Sun–Zhao (3.1), translated by 3
DIGITS = ((0, 1, 2), (6, 9, 12), (3, 4, 6, 7))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def check(ladder, digits):
    end = 1936
    for p in ladder:
        require(p >= 11 and prime(p), "not an admissible prime")
        require(16 * p**2 <= end, "gap in prime ladder")
        end = 32 * p**2
    require(end >= 32 * (300 * 1024)**2, "short ladder")

    for group in digits:
        require(all(0 <= d <= 12 for d in group), "digit out of range")
    for i, j in ((0, 1), (2, 2)):
        require({a+b for a in digits[i] for b in digits[j]} >= set(range(6, 15)),
                "middle digit uncovered")

    totals = []
    for e in range(7, 15):
        total = 0
        for h in range(4):
            def w(i, j):
                return max(sum(a+b+q+8 == e+8*h for a in digits[i] for b in digits[j])
                           for q in (0, 1))
            total += (2*w(0, 0) + 2*w(1, 1) + 4*w(0, 2) + 4*w(1, 2)
                      + max(4*w(0, 1), 2*w(2, 2)))
        require(total <= 32, "digit cap exceeded")
        totals.append(total)
    return totals


def sample(m):
    require(m > 0, "positive modulus required")
    if m <= 1936:
        return {k*i % m for k in (1, 44) for i in range(44)}
    p = next(p for p in range(max(11, isqrt(m // 32)), isqrt(m // 16) + 1)
             if m <= 32*p*p and prime(p))
    s = next(x for x in range(1, p) if pow(x, (p-1)//2, p) == p-1
             and (x+1)*(x+3)*(3*x+1) % p)
    slopes = (s+1, s*(s+1), 2*s)
    period = 8*p*p
    base = {(x + p*(e + 8*k*x*x)) % period for k, group in zip(slopes, DIGITS)
            for x in range(p) for e in group}
    return {a+j for a in base for j in range(0, period + m//2 - a, period)}


if __name__ == "__main__":
    print("Digit caps:", check(PRIMES, DIGITS))
    for ladder, digits in ((PRIMES[1:], DIGITS), (PRIMES, ((1, 2), *DIGITS[1:]))):
        try:
            check(ladder, digits)
        except ValueError:
            continue
        raise RuntimeError("mutation accepted")
    print("Prime ladder and mutation tests passed.")
    if len(argv) == 2:
        modulus = int(argv[1])
        basis = sample(modulus)
        counts = [0] * modulus
        for u in basis:
            for v in basis:
                counts[(u+v) % modulus] += 1
        require(1 <= min(counts) <= max(counts) <= 96, "bad sample")
        print(f"m={modulus}, size={len(basis)}, min={min(counts)}, max={max(counts)}")
