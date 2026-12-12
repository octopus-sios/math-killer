#!/usr/bin/env python3
"""Independent exact spot checks; the infinite claim is proved symbolically."""
from math import gcd


def parameters(t):
    y = 12*t + 15
    d = y*y + y - 1
    s = d*(y*y - 3*y - 5) + 4*y
    n = d*(s + 3)*((y - 3)*s + 12)
    xs = (0, 4, y - 3, y*y - 2*y - 4, y**3 - 2*y*y - 7*y, 4*((t + 1)*s + 3*t + 4))
    return n, s, [12 + x*s for x in xs]


def check(n, s, ds):
    if not (s > 12 and n > 0 and gcd(n, s) == gcd(12, s) == 1):
        raise ValueError("parameters")
    if len(ds) != 6 or sorted(set(ds)) != ds:
        raise ValueError("distinctness")
    for d in ds:
        if d <= 0 or d % s != 12 or n % d:
            raise ValueError("divisor")
    if n**4 >= s**11:
        raise ValueError("size")


if __name__ == "__main__":
    for t in range(10001):
        check(*parameters(t))
    n, s, ds = parameters(0)
    ds[3] += s  # preserve the residue and ordering
    try:
        check(n, s, ds)
    except ValueError as exc:
        if str(exc) != "divisor":
            raise
    else:
        raise RuntimeError("mutation survived")
    print("PASS: t=0,...,10000; corrupted divisor rejected")
