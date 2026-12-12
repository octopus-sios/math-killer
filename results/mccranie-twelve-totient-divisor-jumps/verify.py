"""Independent finite checks for the jump exclusions. Run with Python 3."""
from math import gcd


def products(n):
    phi, sigma, p = n, 1, 2
    while n > 1:
        if n % p == 0:
            phi -= phi // p
            geom = 1
            while n % p == 0:
                n //= p
                geom = p * geom + 1
            sigma *= geom
        p += 1
    return phi, sigma


def direct(n):
    return (sum(gcd(i, n) == 1 for i in range(1, n + 1)),
            sum(i for i in range(1, n + 1) if n % i == 0))


def cases():
    for k in range(1, 50):
        yield 4*k, 4*k+12, 12
    for k in range(22):
        u = 3*(6*k+1)
        yield u, u+6, 4
    for k in range(21):
        u = 3*(6*k+5)
        yield u, u+12, 12


def check(values):
    for u, v, s in cases():
        if values[u] != direct(u) or values[v] != direct(v):
            raise ValueError("arithmetic mismatch")
        if values[v] == (values[u][0] + 12, values[u][1] + s):
            raise ValueError(f"unexcluded pair: {u}, {v}")


if __name__ == "__main__":
    table = {n: products(n) for u, v, _ in cases() for n in (u, v)}
    check(table)
    table[4] = table[4][0], table[4][1] + 1
    try:
        check(table)
    except ValueError as exc:
        if str(exc) != "arithmetic mismatch":
            raise
    else:
        raise RuntimeError("mutation accepted")
    print("92 cases excluded; corrupted divisor sum rejected")
