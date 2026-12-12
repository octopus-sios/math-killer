"""Exact integer checks for the rank-seven bounds. Run: python3 verify.py"""
from math import comb


def counts(q):
    m = q*q + q + 1
    points = q**4 + m
    affine_lines = q**3 * (q**3 + q**2 + q + 1)
    other_lines = q**4 * m + comb(m, 2)
    planes = q**2 * (q**2 + 1) * m
    short = q**4 * comb(m, 2)
    triples = short + comb(m, 3)
    proper = points + affine_lines + other_lines + planes + triples
    incidences = (q * affine_lines + 2 * other_lines
                  + (3*q*q + q + 1) * planes + 6 * triples)
    return 2*points, 3 + 3*proper + incidences, short, planes*(q*q + q)*q


def check(q, witness):
    if witness != counts(q):
        raise ValueError("incorrect flag data")
    d, z, a, c = witness
    # Uniform wedge loss estimate through the last degree of the range.
    if not (q >= 1024 and 0 < q*q//8 <= d - 6
            and 8*2*(q*q + 1)*(q*q//8) <= d):
        raise ValueError("outside range")
    # Bounds scaled by 8/B, valid simultaneously for all the indicated i.
    lower1 = 7*a*a - 16*a
    upper2 = 24*z*z
    lower3 = 7*c*c - 48*z*c
    if not (lower1 >= q**16 and lower3 >= 4*q**18
            and upper2 <= 8*192*q**16 and upper2**2 < lower1*lower3):
        raise ValueError("insufficient gap")
    return lower1, upper2, lower3


if __name__ == "__main__":
    # Polynomial identity by interpolation (degree at most eight).
    coeff = (36, 24, 63, 87, 186, 162, 183, 84, 45)
    for t in range(2, 11):
        if 6*counts(t)[1] != sum(a*t**j for j, a in enumerate(coeff)):
            raise ValueError("incorrect expansion")
    q = 2**10
    # Fixed certificate independently calculated from the flag f-vector.
    good = (2199025354754, 9083507124339051002859526,
            605644654912486558924800, 1240361436160489098628300800)
    print("q, D, Z, A, C:", q, *good)
    print("scaled bounds (8/B):", *check(q, good))
    try:
        check(q, (*good[:3], good[3] + 1))
    except ValueError as exc:
        if str(exc) != "incorrect flag data":
            raise
        print("corrupted flag count rejected")
    else:
        raise RuntimeError("mutation accepted")
