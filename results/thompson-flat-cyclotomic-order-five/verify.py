"""Check the illustrative quinary residue class in PROOF.md with exact fractions."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

PRIMES = (131, 139, 191, 257)
M = prod(PRIMES)
A = 636512754
B = 65


def ratio(b):
    # O(b)/E(b) with O and E as in (1). Here the argument is a unit.
    out = Fraction(1)
    for k in range(1, 5):
        for factors in combinations(PRIMES, k):
            u = prod(factors)
            d = Fraction(min(b % u, (-b) % u), u)
            out *= d if k % 2 else 1 / d
    return out


def passes(a):
    return gcd(a, M) == 1 and ratio(B) > 2**15 * M * ratio(B * a)


if __name__ == "__main__":
    if M != 893825183 or gcd(B, M) != 1:
        raise ValueError("invalid modulus or witness")
    for p in PRIMES:
        if p <= 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise ValueError(f"{p} is not an odd prime")
    if tuple(B * A % p for p in PRIMES) != (1, 138, 2, 255):
        raise ValueError("wrong CRT residues")
    if ratio(B) != B or len(set(PRIMES)) != 4 or not passes(A):
        raise ValueError("invalid prime tuple or failing test")
    if gcd(A + 1, M) != 1 or passes(A + 1):
        raise ValueError("the altered unit must fail the inequality")
    print("PASS: arithmetic progression certificate; +1 mutation rejected")
