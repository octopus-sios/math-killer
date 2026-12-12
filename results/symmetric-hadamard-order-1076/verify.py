"""Symmetric Hadamard matrix of order 6484. Python 3.10+, standard library."""
from itertools import product

Q = 1621
G = list(product(range(3), range(3), range(3), range(3), range(5)))
X = list(range(1, Q))
MASKS = (1438659153089431056627570, 2320047725885350093048213, 551654328496667448216830,
         2022376413073993661434321, 1590276960696431757987814, 754294412639627167888938)


def add(x, y):
    return tuple((a+b) % m for a, b, m in zip(x, y, (3, 3, 3, 3, 5)))


def mu(x):
    a, b, c, d, e = x
    return -b % 3, a, -d % 3, c, 2*e % 5


def neg(x):
    return mu(mu(x))


def sign(x, masks):
    a, b, c, d, e = x
    m = masks[min(e, 5-e)]
    return 2*((m >> (a + 3*b + 9*c + 27*d)) & 1)-1


def sequences():
    a = {x: sign(x, MASKS[:3]) for x in G}
    b = {x: sign(x, MASKS[3:]) for x in G}
    return a, b, {x: b[mu(x)] for x in G}, {x: a[mu(x)] for x in G}


def check_correlations(fs):
    for d in G:
        pairs = [(x, add(x, d)) for x in G]
        s = sum(f[x]*f[y] for f in fs for x, y in pairs)
        if s != (1620 if d == G[0] else 0):
            raise ValueError(f"bad autocorrelation at {d}: {s}")


def build_k(fs):
    # Reorder row pairs by x, -x and column pairs by y, 2/y.
    gs = [[1, 2, 3, 4], [-2, 1, -4, 3], [-3, 4, 1, -2], [-4, -3, 2, 1]]
    rot = {x: mu(x) for x in G}
    rev = {x: neg(x) for x in G}
    rows, cols = {}, {}
    for u, (i, x) in enumerate(product((0, 2), G), 1):
        rows[u] = (i, x)
        rows[Q-u] = (i ^ 1, rot[x] if i == 0 else rev[rot[x]])
    tau = {y: 2*pow(y, -1, Q) % Q for y in X}
    for y, (j, z) in zip((y for y in X if y < tau[y]), product((0, 1), G), strict=True):
        cols[y] = (j, z, 1)
        cols[tau[y]] = (j ^ 2, rev[rot[z]] if j == 0 else rot[z], 2*j-1)

    sums = {x: {y: add(x, y) for y in G} for x in G}
    k = {}
    for u in X:
        i, x = rows[u]
        row = []
        for j, y, t in (cols[v] for v in X):
            idx = gs[i][j]
            arg = sums[rev[x]][y] if i == j else sums[x][y]
            if i != j and (not i or not j):
                arg = rev[arg]
            row.append(t * (1 if idx > 0 else -1) * fs[abs(idx)-1][arg])
        k[u] = row
    if not all(k[Q-u][tau[v]-1] == k[u][v-1] for u in X for v in X):
        raise ValueError("involution mismatch")
    return k, tau


def matrix(k, tau):
    # First 2*(Q-1) indices in two copies; then two copies of infinity, 0, 1,...,Q-1.
    chi = [0] + [-1]*(Q-1)
    for x in X:
        chi[x*x % Q] = 1
    for s in (1, -1):
        for x in X:
            a = [chi[(x+y) % Q] for y in X]
            b = [1, chi[x]] + [s*v for v in k[x]]
            a[-x] = s
            c = a.copy()
            c[-x] = -s
            yield a + c + b + b
    kt = list(zip(*(k[x] for x in X)))
    for s in (1, -1):
        for w in [-1, 0] + X:
            if w == -1:
                b = [1]*(2*(Q-1))
                p, i, v = 1, 1, [1, 0] + chi[1:]
            elif w == 0:
                b = chi[1:]*2
                p, i, v = 1, 0, [0, -1] + [-1]*(Q-1)
            else:
                col = list(kt[w-1])
                b = col + [-a for a in col]
                p, i = -1, tau[w]+1
                v = [chi[w], -1] + [chi[(w*y-2) % Q] for y in X]
            c = [s*t for t in v]
            d = [-t for t in c]
            c[i] = d[i] = p
            yield b + c + d


def check_full(rows):
    n = 4*Q
    packed = []
    cols = [bytearray(n//8+1) for _ in range(n)]
    for i, row in enumerate(rows):
        if len(row) != n or not set(row) <= {-1, 1}:
            raise ValueError("shape or alphabet")
        b = bytearray(n//8+1)
        for j, v in enumerate(row):
            if v == 1:
                b[j//8] |= 1 << (j % 8)
                cols[j][i//8] |= 1 << (i % 8)
        packed.append(int.from_bytes(b, "little"))
    if len(packed) != n or packed != [int.from_bytes(c, "little") for c in cols]:
        raise ValueError("not square and symmetric")
    for i, u in enumerate(packed):
        for j in range(i):
            if (u ^ packed[j]).bit_count() != n//2:
                raise ValueError(f"rows {i}, {j} not orthogonal")
    print(f"PASS: symmetric sign matrix of order {n}, all {n*(n-1)//2} row pairs")


if __name__ == "__main__":
    fs = sequences()
    check_correlations(fs)
    damaged = sequences()
    damaged[0][G[0]] *= -1
    try:
        check_correlations(damaged)
    except ValueError as exc:
        print("PASS: corrupted witness rejected:", exc)
    else:
        raise RuntimeError("negative control passed unexpectedly")
    check_full(matrix(*build_k(fs)))
