#!/usr/bin/env python3
"""Exact certificate check. Python 3.10+ and g++ (C++17); no Python packages."""
import itertools
from collections import Counter, defaultdict
from pathlib import Path
import subprocess
import tempfile


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


# Exhaustive enumeration, pruning only by linear isomorphisms.
def signature(S):
    q = [0]*64
    for i in S:
        for j in S:
            q[i ^ j] += 1
    return tuple((i in S, q[i], sum(q[i ^ j] for j in S)) for i in range(64))


def isomorphic(A, B):
    # A,B are signatures, whose first components are membership bits.
    # Match the vectors of successive basis extensions of a subspace.
    freq = Counter(A)
    order = sorted(range(1, 64), key=lambda x: freq[A[x]])
    choices = [[v for v in range(1, 64) if B[v] == a] for a in A]

    def extend(X, Y):
        if len(X) == 64:
            return True
        x = next(u for u in order if u not in X)
        U = [u ^ x for u in X]
        for y in choices[x]:
            if y not in Y and all(A[u] == B[v ^ y] for u, v in zip(U, Y)):
                if extend(X + U, Y + [v ^ y for v in Y]):
                    return True
        return False

    return A[0] == B[0] and extend([0], [0])


def restrictions():
    current = [frozenset()]
    while current:
        buckets = defaultdict(list)
        following = []
        for S in current:
            yield S
            # Any sum-free set minus one point is still sum-free.
            forbidden = {x ^ y for x in S for y in S} | S | {0}
            for z in range(1, 64):
                if z not in forbidden:
                    T = S | {z}
                    a = signature(T)
                    group = buckets[tuple(sorted(a))]
                    if not any(isomorphic(a, b) for b in group):
                        group.append(a)
                        following.append(T)
        current = following


def chi(h, i):
    return (-1)**((h & i).bit_count())


def spread(s, h, tag):
    """Signed extension of one value to its orbit."""
    J = range(4)
    B, C, D = tag % 16, tag//16 % 16, tag//256
    for p in itertools.permutations([1, 2, 3]):
        g = (0,) + p
        k = next(k for k in J if all(chi(k, i) == chi(h, g[i]) for i in J))

        def mask(b, j):
            return sum(((b >> (g[i] ^ j)) & 1) << i for i in J)

        for i, j in itertools.product(J, repeat=2):
            u, v, w = mask(B, i), mask(C, j), mask(D, i ^ j)
            for a, b in ((v, w), (w, v)):
                yield (mask(s, 0), k, u + 16*a + 256*b), chi(h, i)


def tables(path):
    tests, ids, table = [], {}, {}
    for line in path.read_text().splitlines():
        s, h, kind, weight, *fields = line.split()
        s, h, weight = int(s), int(h), int(weight)
        check(kind in ('Q', 'F') and weight > 0 and 0 <= s < 16 and
              0 <= h < 4 and (kind == 'Q' or h == 0), 'test header')
        values = {}
        for pair in fields:
            t, v = map(int, pair.split(':'))
            check(0 <= t < 4096, 'tag')
            code = ids.setdefault((s, h, t), len(ids)+1)
            for args, sign in spread(s, h, t):
                a = sign * code
                check(table.setdefault(args, a) == a, 'inconsistent signed orbit')
            values[code-1] = v
        tests.append((kind, weight, values))
    return tests, ids, table


COUNTER = r'''
// Count the integer matrices for a single six-dimensional restriction at a time.
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;

int tag[16][4][4096], W[4][16], size4[16];
vector<int> Z[16];
struct Pair { int x,y,z,w; };
vector<Pair> paired;

int main() {
    // Character sums of 4-bit masks.
    for(int h=0;h<4;h++) for(int b=0;b<16;b++)
        for(int i=0;i<4;i++) if((b>>i)&1)
            W[h][b] += __builtin_parity(i&h) ? -1 : 1;
    for(int b=0;b<16;b++) size4[b] = W[0][b];

    // Nonzero z modulo x. For the cross term take x<y and
    // require x,y,z,w independent in the quotient of order 16.
    for(int x=1;x<16;x++) for(int z=1;z<16;z++)
        if(z<(x^z)) Z[x].push_back(z);
    for(int x=1;x<16;x++) for(int y=x+1;y<16;y++)
        for(int z:Z[x]) for(int w:Z[y]) {
            auto in_plane = [=](int v){return !v || v==x || v==y || v==(x^y);};
            if(!in_plane(z) && !in_plane(w) && !in_plane(z^w))
                paired.push_back({x,y,z,w});
        }
    if(paired.size()!=2520) return 1;

    int n, entries;
    if(!(cin>>n>>entries) || n<1 || n>1000) return 1;
    for(int i=0;i<entries;i++){
        int s,h,b,v;
        if(!(cin>>s>>h>>b>>v) || s<0 || s>=16 || h<0 || h>=4 ||
           b<0 || b>=4096 || v < -n || v>n) return 1;
        tag[s][h][b]=v;
    }
    int cases;
    if(!(cin>>cases)) return 1;
    for(int c=0;c<cases;c++) {
        int f[64], total=0;
        for(int &u:f) {
            if(!(cin>>u) || (u!=0 && u!=1)) return 1;
            total+=u;
        }
        vector<int> Q(n*n), F(n*n);
        auto add = [&](int i,int j,int q,int p) {
            if(!i || !j) return;
            int k=(abs(i)-1)*n+abs(j)-1;
            int sign=(i<0)==(j<0)?1:-1;
            Q[k]+=sign*q;
            F[k]+=sign*p;
        };
        // One ordered basis a,b per two-space; extend it linearly.
        int planes=0;
        for(int a=1;a<64;a++) for(int b=a+1;b<64;b++) if(b<(a^b)) {
            ++planes;
            int t[4]={0,a,b,a^b}, r[16]={}, count=1;
            bool seen[64]={};
            for(int i:t) seen[i]=true;
            for(int v=1;v<64;v++) if(!seen[v]) {
                for(int j=0;j<count;j++){
                    r[j+count]=r[j]^v;
                    for(int i:t) seen[r[j+count]^i]=true;
                }
                count*=2;
            }
            if(count!=16) return 1;
            int B[16]={}, m[16];
            for(int x=0;x<16;x++){
                for(int i=0;i<4;i++) B[x]+=f[r[x]^t[i]]<<i;
                m[x]=size4[B[x]];
            }
            for(int h=0;h<4;h++) {
                int g[16][16];
                for(int x=1;x<16;x++) for(int z:Z[x])
                    g[x][z]=tag[B[0]][h][B[x]+16*B[z]+256*B[x^z]];
                for(int x=1;x<16;x++) for(int z:Z[x]) for(int w:Z[x]) if(z!=w){
                    int outside=total-m[0]-m[x]-m[z]-m[w]-m[x^z]-m[x^w]-m[z^w]-m[x^z^w];
                    add(g[x][z],g[x][w],outside-4,0);
                }
                for(auto [x,y,z,w]:paired)
                    add(g[x][z],g[y][w],2*W[h][B[x^y]],h==0?8:0);
            }
        }
        if(planes!=651) return 1;
        // Only the symmetric part matters.
        for(int i=0;i<n;i++) for(int j=0;j<=i;j++){
            int q=Q[i*n+j], p=F[i*n+j];
            if(i!=j){ q+=Q[j*n+i]; p+=F[j*n+i]; }
            if(q || p) cout<<i<<" "<<j<<" "<<q<<" "<<p<<"\n";
        }
        cout<<"-\n";
    }
}
'''

def contributions(tests, ids, table, sets):
    n = len(ids)
    forms = defaultdict(list)
    for r, (kind, _, values) in enumerate(tests):
        for i, x in values.items():
            for j, y in values.items():
                if i >= j:
                    forms[i, j].append((r, kind, x*y))
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        (base/'count.cpp').write_text(COUNTER)
        subprocess.run(['g++', '-std=c++17', '-O3', str(base/'count.cpp'),
                        '-o', str(base/'count')], check=True)
        with (base/'input').open('w') as f:
            print(n, len(table), file=f)
            for args, code in table.items():
                print(*args, code, file=f)
            print(len(sets), file=f)
            for S in sets:
                print(*(int(i in S) for i in range(64)), file=f)
        with (base/'input').open() as f:
            with subprocess.Popen([str(base/'count')], stdin=f, stdout=subprocess.PIPE,
                                  text=True) as proc:
                row = [0]*len(tests)
                for line in proc.stdout:
                    if line == '-\n':
                        yield row
                        row = [0]*len(tests)
                    else:
                        i, j, q, p = map(int, line.split())
                        for r, kind, v in forms[i, j]:
                            row[r] += (q if kind == 'Q' else p)*v
                check(proc.wait() == 0, 'counter failed')


def validate(weights, rows):
    check(all(w > 0 for w in weights), 'weights')
    scores = [sum(w*v for w, v in zip(weights, row)) for row in rows]
    check(max(scores) <= 0, 'positive orbit score')
    return [i for i, v in enumerate(scores) if v == 0]


def main():
    tests, ids, table = tables(Path(__file__).with_name('data')/'weights.txt')
    sets = list(restrictions())
    print(len(sets), 'restrictions;', len(tests), 'tests', flush=True)
    rows = list(contributions(tests, ids, table, sets))
    check(len(rows) == len(sets), 'incomplete output')
    weights = [w for _, w, _ in tests]
    tight = validate(weights, rows)
    # The zero-score alternatives are all pullbacks of the five-cap.
    shapes = [(0, set()), (3, {1}), (2, {1}), (1, {1}),
              (3, {1, 2, 4}), (4, {1, 2, 4, 8, 15})]
    examples = [signature({x for x in range(64) if x % (1 << k) in B})
                for k, B in shapes]
    for i in tight:
        A = signature(sets[i])
        check(any(sorted(A) == sorted(B) and isomorphic(A, B) for B in examples),
              'unclassified zero score')
    print('All scores nonpositive;', len(tight), 'zeros, all classified.')
    # Deliberately break the certificate by increasing one positive weight.
    bad = weights.copy()
    row, k = next((row, i) for row in rows for i, v in enumerate(row) if v > 0)
    bad[k] += 1 - sum(w*v for w, v in zip(weights, row))
    try:
        validate(bad, rows)
    except ValueError as exc:
        check(str(exc) == 'positive orbit score', 'mutation')
        print('Corrupted certificate rejected.')
    else:
        raise AssertionError('mutation accepted')


if __name__ == '__main__':
    main()
