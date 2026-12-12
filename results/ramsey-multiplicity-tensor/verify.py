"""Python 3.10+; run python3 verify.py. No nonstandard modules, no floats."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb

Z = (13, 14, 7, 11, 19, 35)
MASKS = Z + tuple(z ^ 63 for z in Z) + (63,)
EDGES = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
PERMS = [tuple(EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES)
         for p in permutations(range(4))]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def edge_type(x):
    # Low six bits are the binary difference. High field is zero iff
    # the Z/3 labels are equal; both nonzero differences act alike.
    if x in MASKS:
        return MASKS.index(x)
    bit = (x >= 64) ^ (x & 3 == 3) ^ (x & 12 == 12) ^ (x & 48 == 48)
    return 13 if bit else 14


def base_counts():
    table = [edge_type(x) for x in range(256)]
    raw = Counter((table[x], table[y], table[z], table[x ^ y],
                   table[x ^ z], table[y ^ z])
                  for x, y, z in product(range(192), repeat=3))
    require(sum(raw.values()) == 192**3, 'base total')
    merged = Counter()
    for row, count in raw.items():
        if 13 in row and 14 in row:
            continue
        key = min(tuple(row[i] for i in p) for p in PERMS)
        merged[key] += count
    return merged


def dot(x, y):
    return (x & y).bit_count() & 1


def blue(dim):
    if dim == 4:
        maps = [(1, 2), (4, 8), (7, 10), (5, 11), (9,), (6,)]
        target = (0, 0, 1, 2, 0, 0)
    else:
        maps = [(1, 2), (4, 8), (9, 22), (5, 25), (7, 19), (11,)]
        target = (0, 0, 1, 0, 1, 1)
    out = [[] for _ in range(15)]
    for t in range(1 << dim):
        score = 0
        for i, forms in enumerate(maps):
            label = sum(dot(t, f) << j for j, f in enumerate(forms))
            hit = label == target[i]
            score += len(forms) * hit
            out[i].append(53 * len(forms) * (label == 0))
            out[i + 6].append(53 * len(forms) * hit)
        out[12].append(120 if score >= 5 else 29 if score == 2 else 0)
        out[13].append(0)
        out[14].append(120)
    if dim == 5:
        def replace(i, full, part, value):
            out[i] = [120 if t in full else value if t in part else 0
                      for t in range(32)]
        replace(3, {2, 15, 21, 24}, {0, 7, 10, 13, 16, 23, 26, 29}, 46)
        replace(9, {0, 13, 23, 26}, {2, 5, 8, 15, 18, 21, 24, 31}, 46)
        replace(12, {0, 1, 2, 7, 8, 12, 15, 16, 17, 18, 21, 24, 26, 28},
                {4, 19}, 54)
    return out


def count(counts, rows):
    n = len(rows[0])
    total = 0
    for indices, mult in counts.items():
        a, b, c, d, e, f = (rows[i] for i in indices)
        val = 0
        for i in range(n):
            for j in range(n):
                u = a[i] * b[j] * d[i ^ j]
                v = (120-a[i]) * (120-b[j]) * (120-d[i ^ j])
                if not u and not v:
                    continue
                for k, w in enumerate(c):
                    x, y = e[i ^ k], f[j ^ k]
                    val += u*w*x*y + v*(120-w)*(120-x)*(120-y)
        total += mult * val
    return F(total, (192*n)**3 * 120**6)


EXPECTED = {4: F(679433162988741019, 22543424343244800000),
            5: F(7863804753128183, 260919263232000000)}


def verify(counts, dim, rows):
    n = 1 << dim
    require(len(rows) == 15 and all(len(r) == n for r in rows), 'shape')
    require(all(type(x) is int and 0 <= x <= 120 for r in rows for x in r),
            'probabilities')
    require(rows[13:] == [[0]*n, [120]*n], 'hard colors')
    result = count(counts, rows)
    require(result == EXPECTED[dim], 'density mismatch')
    return result


def benchmark(counts):
    # Tally the monomials of the red and blue products for W3072.
    # Encode gamma, delta, 1, 0 by 1, 8, 64, 128; no carries in
    # either of the first two base-8 digits when summing six codes.
    masks = (1, 2, 3, 4, 8, 12)
    rows = [[64 if dot(t, m) else 1 for t in range(16)] for m in masks] * 2
    rows += [[8 if (t & 3 and t & 12) else 128 for t in range(16)],
             [64]*16, [128]*16]
    hist = Counter()
    for indices, mult in counts.items():
        a, b, c, d, e, f = (rows[i] for i in indices)
        for i in range(16):
            for j in range(16):
                u = a[i] + b[j] + d[i ^ j]
                for k in range(16):
                    hist[u + c[k] + e[i ^ k] + f[j ^ k]] += mult
    p = Counter()
    for code, mult in hist.items():
        i, j, h = code % 8, code // 8 % 8, code // 64
        if h == 6-i-j:   # no fixed zeros
            p[i, j] += mult
        if h == 2*(6-i-j):  # no fixed ones
            for r, s in product(range(i+1), range(j+1)):
                p[r, s] += mult * (-1)**(r+s) * comb(i, r) * comb(j, s)
    # Uniform Hessian bounds on the unit square. Keep the constant
    # and all negative terms on the diagonal, use l1 off-diagonal.
    xx = sum(i*(i-1)*v for (i, j), v in p.items() if (i, j) == (2, 0) or v < 0)
    yy = sum(j*(j-1)*v for (i, j), v in p.items() if (i, j) == (0, 2) or v < 0)
    xy = sum(i*j*abs(v) for (i, j), v in p.items())
    require((xx, yy, xy) == (103979520, 1936224, 9780480), 'Hessian')
    require(xx > 0 and xx*yy > xy**2, 'convexity')
    g, d = F(558335920, 10**9), F(953111123, 10**9)
    val = gx = dy = 0
    for (i, j), v in p.items():
        term = v*g**i*d**j
        val += term
        gx += i*term/g
        dy += j*term/d
    return (val - abs(gx) - abs(dy)) / 3072**3


if __name__ == '__main__':
    counts = base_counts()
    bound = benchmark(counts)
    require(bound > F(30138877991, 10**12), 'benchmark')
    for dim in (4, 5):
        rows = blue(dim)
        val = verify(counts, dim, rows)
        require(val < F(30138877991, 10**12), 'comparison')
        print(192 << dim, val)
    # Keep all probabilities valid and all row sums intact.
    rows[0][0] -= 1
    rows[0][1] += 1
    try:
        verify(counts, 5, rows)
    except ValueError as exc:
        if str(exc) != 'density mismatch':
            raise
    else:
        raise AssertionError('mutant accepted')
    print('PASS: both beat all W3072 parameters; corrupted witness rejected')

