#!/usr/bin/env python3
"""Exact prefix certificate for the (S)-(P) LP, not the integer problem.

Run: python3 results/emc-k3-lp-tightness/verify.py
Uses only the Python standard library. See PROOF.md for the prefix argument.
"""

from math import comb

R = 58
N = 3 * R + 1
# Entry 0 is unused: tests are on nonempty prefixes.
B = [min((k + 1) // 2, (k + 11) // 3, (N + k + 8) // 6)
     for k in range(N + 1)]


def check(b):
    if len(b) != N + 1 or b[1] != 1:
        raise ValueError("the one-place test must separate sets containing 0")

    # The two Boolean states record whether ALL tests so far have passed.
    # A full edge's doubled weight is 1 - low + high.
    dp = {(0, True, True): 1}
    for k in range(1, N + 1):
        low = [z < b[k] for z in range(k + 1)]
        high = [(k != 1 or z > 0) and k < z + 2 * b[k]
                for z in range(k + 1)]
        if k == 1 and (low != [True, False] or high != [False, True]):
            raise ValueError("first prefix: box or matching")
        if low != sorted(low, reverse=True) or high != sorted(high):
            raise ValueError(f"shift at {k}")
        if not low[k // 3]:
            raise ValueError(f"threshold at {k}")
        # A pair row implies 2*z_e + z_c <= k. If c passes high,
        # even the largest possible z_e must pass low.
        for zc in range(k + 1):
            if high[zc] and not low[(k - zc) // 2]:
                raise ValueError(f"pair at {k}")

        nxt = {}
        for (z, lo, hi), ways in dp.items():
            for j in (z, z + 1):  # omit or take k-1
                if j <= R <= j + N - k:
                    key = (j, lo and low[j], hi and high[j])
                    nxt[key] = nxt.get(key, 0) + ways
        dp = nxt

    counts = [0, 0, 0]
    for (z, lo, hi), ways in dp.items():
        if z != R or (lo and hi):
            raise ValueError("invalid terminal state")
        counts[1 - lo + hi] += ways
    total = comb(N, R)
    if sum(counts) != total:
        raise ValueError("edge count")
    target = total - comb(N - 2, R)
    doubled = counts[1] + 2 * counts[2]
    if doubled <= 2 * target:
        raise ValueError("no strict LP gap")
    return counts, target, doubled


def self_test():
    for k, value, reason in [(3, 1, "threshold at 3"), (1, 2, "the one-place test")]:
        broken = B.copy()
        broken[k] = value
        try:
            check(broken)
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise RuntimeError(f"accepted corrupted b({k})")


if __name__ == "__main__":
    self_test()
    distribution, u, obj2 = check(B)
    print("counts for 0, 1/2, 1:", *distribution)
    print("U =", u)
    print("2 * objective =", obj2)
    print("2 * (objective - U) =", obj2 - 2 * u)
    print("PASS (including corrupted-barrier tests)")
