#!/usr/bin/env python3
"""Verify the digit costs for all six interval profiles. Python 3, no dependencies."""
from collections import Counter

A = ((0, 1), (6, 7, 9, 11, 13), (3, 4, 6, 7))
B = ((0, 2), (8, 9, 10, 13, 14), (4, 5, 7, 8))
TYPES = ((0, 0), (1, 1), (0, 2), (1, 2), (0, 1), (2, 2))
# rows: nearest, second, farthest; entries in TYPES order
PROFILES = (
    ((3, 1, 2, 1, 1, 2), (2, 0, 2, 1, 1, 1), (1, 0, 0, 0, 0, 0)),
    ((4, 1, 3, 1, 1, 2), (2, 0, 1, 0, 1, 1), (1, 0, 1, 0, 0, 0)),
    ((3, 0, 2, 1, 1, 2), (3, 0, 2, 1, 1, 1), (0, 0, 0, 0, 0, 0)),
    ((4, 1, 3, 1, 1, 2), (2, 0, 2, 0, 1, 1), (1, 0, 0, 0, 0, 0)),
    ((5, 1, 3, 1, 1, 3), (2, 0, 1, 0, 0, 0), (1, 0, 1, 0, 0, 0)),
    ((4, 0, 3, 1, 1, 2), (3, 0, 2, 0, 1, 1), (0, 0, 0, 0, 0, 0)),
)


def costs(digits, first, steps, profiles=PROFILES):
    """For each profile maximize jointly over the three middle digits."""
    counts = [Counter(a + b for a in digits[i] for b in digits[j]) for i, j in TYPES]
    for digit in range(first - 1, first + 8):
        if not (counts[4][digit] and counts[5][digit]):
            raise ValueError(f"uncovered digit: {digit}")
    if any(not 0 <= a <= 14 for ds in digits for a in ds):
        raise ValueError("digit out of range")

    def bound(row, e):
        total = 0
        # Here e is reduced modulo 8, not the shifted representative for coverage.
        for h in range(4):
            t = e + 8*h
            a, b, c, d, f, g = (k * max(r[t], r[t-1]) for k, r in zip(row, counts))
            total += 2*a + 2*b + 4*c + 4*d + max(4*f, 2*g)
        return total

    answer = []
    for profile in profiles:
        x, y, z = ([bound(row, e) for e in range(8)] for row in profile)
        cap = max(x[i] + y[(i+j) % 8] + z[(i+k) % 8]
                  for i in range(8) for j, k in steps)
        if cap > 88:
            raise ValueError(f"budget exceeded: {cap}")
        answer.append(cap)
    return answer


def main():
    near = [(j, k) for j in (-1, 0, 1) for k in (-1, 0, 1)]
    for digits, first, steps in [(A, 7, near), (B, 9, [(2, -2), (-2, 2)]),
                                 (A, 7, [(4, 4)])]:
        print(costs(digits, first, steps))
    for digits, profiles in [(((0,), *A[1:]), PROFILES),
                             (A, (((9,)*6,)*3,))]:
        try:
            costs(digits, 7, near, profiles)
        except ValueError:
            continue
        raise RuntimeError("failed to reject mutation")
    print("Both mutation checks passed")


if __name__ == "__main__":
    main()
