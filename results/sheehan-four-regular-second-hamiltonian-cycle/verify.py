"""Exact profile calculus for graphs of treewidth at most four."""
from functools import cache
from itertools import combinations, permutations
from collections import defaultdict
CAP = 6
MAX = 5

def signatures(b):
    # -1 unused, -2 saturated, otherwise index of mate. None is a finished tour.
    def gen(row):
        try: i = row.index(-3)
        except ValueError:
            yield tuple(row)
            return
        for z in (-1,-2):
            row[i]=z
            yield from gen(row)
        for j in range(i+1,b):
            if row[j]==-3:
                row[i],row[j]=j,i
                yield from gen(row)
                row[j]=-3
        row[i]=-3
    return [*gen([-3]*b),None]
S = [signatures(b) for b in range(MAX+1)]
I = [{s:i for i,s in enumerate(ss)} for ss in S]
COMPLETE = [len(ss)-1 for ss in S]
INVALID = object()

def link(s,i,j):
    """Insert an edge, or a compressed path, between two boundary vertices."""
    if s is None or s[i]==-2 or s[j]==-2: return INVALID
    a,c=s[i],s[j]
    t=list(s)
    t[i]=t[j]=-2
    if a==j:
        return None if all(z==-2 for z in t) else INVALID
    a = i if a==-1 else a
    c = j if c==-1 else c
    t[a],t[c] = c,a
    return tuple(t)

def combine(s,t,b):
    if s is None or t is None:
        return None if (s if t is None else t)==(-1,)*b else INVALID
    u=list(s)
    for i,x in enumerate(t):
        if x==-2:
            if u[i]!=-1:return INVALID
            u[i]=-2
    u=tuple(u)
    for i,x in enumerate(t):
        if x>i:
            u=link(u,i,x)
            if u is INVALID:return INVALID
    return u

J = [tuple(tuple(ix.get(combine(s,t,b),-1) for t in ss) for s in ss)
     for b,(ss,ix) in enumerate(zip(S,I))]
IN = [tuple(I[b+1][s+(-1,)] if s is not None else -1 for s in ss)
      for b,ss in enumerate(S[:-1])]
@cache
def forget_map(b,i,ns):
    out=[]
    for s in S[b]:
        need = 0 if s is None or s[i]==-2 else 2 if s[i]==-1 else 1
        col=[]
        for chosen in combinations(ns,need):
            t=s
            for j in chosen:
                t=link(t,i,j)
                if t is INVALID:break
            if t is INVALID:continue
            if t is not None:
                assert t[i]==-2
                t=tuple(x-(x>i) for j,x in enumerate(t) if i!=j)
            col.append(I[b-1][t])
        out.append(col)
    return out
@cache
def admissible(d):
    return tuple(t is None or all(dj-2 <= (2 if x==-2 else int(x>=0)) <= dj for dj,x in zip(d,t))
                 for t in S[len(d)])

P = [[] for _ in S]
for b,ss in enumerate(S):
    for p in permutations(range(b)):
        m=[I[b][tuple(p.index(s[i]) if s[i]>=0 else s[i] for i in p) if s is not None else None] for s in ss]
        P[b].append((p,m))

# Compact: a sparse table is a tuple of (index,count) pairs.
def variants(d,h):
    v=set()
    for p,m in P[len(d)]:
        v.add((tuple(d[i] for i in p),tuple(sorted((m[i],c) for i,c in h))))
    return sorted(v)
def transport(d,h,i,ns):
    nd=tuple(x+int(j in ns) for j,x in enumerate(d) if j!=i)
    ok=admissible(nd); maps=forget_map(len(d),i,ns); g={}
    for s,c in h:
        for t in maps[s]:
            if ok[t]:
                g[t]=min(CAP,g.get(t,0)+c)
    return nd,tuple(sorted(g.items()))
@cache
def operators(d):
    ops=[]
    for i,v in enumerate(d):
        for ns in combinations([j for j,z in enumerate(d) if j!=i and z<4],4-v):
            ops.append((i,ns))
    return ops

@cache
def product_kernel(d,e):
    f=tuple(x+y for x,y in zip(d,e))
    if any(i>4 for i in f):return None
    ok=admissible(f); A=J[len(f)]
    je=[j for j,yes in enumerate(admissible(e)) if yes]
    rows=tuple(tuple((j,A[i][j]) for j in je if A[i][j]>=0 and ok[A[i][j]]) if valid else ()
               for i,valid in enumerate(admissible(d)))
    masks=tuple(sum(1<<j for j,_ in row) for row in rows)
    return f,rows,masks

def digits(h):
    # Each multiplicity (0..6) occupies a 4-bit digit.
    return sum(c << (4*i) for i,c in h)
HIGH=[sum(8 << (4*i) for i in range(len(ss))) for ss in S]
def pack(h):
    return (h,*(sum(1<<i for i,c in h if c<=x) for x in (1,2,5)))

def closure():
    # For each (degrees, marked signature) keep covering lower tables.
    minor=defaultdict(lambda: defaultdict(list))
    q=[]; groups=[defaultdict(list) for _ in S]
    def add(d,h):
        small=[i for i,c in h if c<CAP]
        if not small:return
        if d==(3,3):
            raise AssertionError(('small two-terminal multiplicity',h))
        m=HIGH[len(d)]
        v=digits(h)+m
        B=minor[d]
        # No borrowing between digits: (8+h_i)-a_i is between 2 and 14.
        if all(any(((v-a)&m)==m for a in B[i]) for i in small):return
        vs=variants(d,h)
        for e,g in vs:
            a=digits(g)
            M=minor[e]
            for i,c in g:
                if c<CAP:
                    # The first test is optional; it only keeps the lists short.
                    if not any(((a+m-u)&m)==m for u in M[i]):
                        M[i]=[u for u in M[i] if ((u+m-a)&m)!=m]+[a]
        q.append(vs[0])
    add((),((0,1),))
    for d,h in q:
        b=len(d)
        if b<MAX:add(d+(0,),tuple(sorted((IN[b][i],c) for i,c in h if IN[b][i]>=0)))
        for i,ns in operators(d):add(*transport(d,h,i,ns))
        if not any(d):continue
        D=groups[b];D[d].append(pack(h))
        for e,t in variants(d,h):
            for g,H in D.items():
                if b==MAX and min(e)>0 and min(g)>0:continue
                ker=product_kernel(e,g)
                if ker is None:continue
                f,rows,masks=ker
                a1=a2=a5=0
                for i,c in t:
                    if c<6:a5 |= masks[i]
                    if c<=2:a2 |= masks[i]
                    if c==1:a1 |= masks[i]
                if not a5:continue
                cols={}
                for u,r1,r2,r5 in H:
                    if not ((a1&r5) or (a2&r2) or (a5&r1)):continue
                    if not cols:
                        for i,y in t:
                            for j,z in rows[i]:
                                cols.setdefault(j,[]).append((z,y))
                    out={}
                    for j,w in u:
                        for z,y in cols.get(j,()):
                            out[z]=min(CAP,out.get(z,0)+w*y)
                    add(f,tuple(sorted(out.items())))
    return tuple(sum(len(d)==b for d,h in q) for b in range(MAX+1))

def oracle(b,n,edges):
    """Independent direct subset count: recover boundary mates by traversal."""
    d=tuple(sum(i in e for e in edges) for i in range(b))
    out={}
    for mask in range(1<<len(edges)):
        adj=[[] for _ in range(n)]
        for j,(x,y) in enumerate(edges):
            if mask>>j&1:
                adj[x].append(y);adj[y].append(x)
        if any(len(adj[x])!=2 for x in range(b,n)):continue
        if any(not d[x]-2<=len(adj[x])<=2 for x in range(b)):continue
        row=[-1 if not adj[x] else -2 for x in range(b)]
        seen=set(); valid=True
        for x in range(n):
            if x in seen or not adj[x]:continue
            todo=[x];seen.add(x); cc=[]
            while todo:
                y=todo.pop();cc.append(y)
                for z in adj[y]:
                    if z not in seen:
                        seen.add(z);todo.append(z)
            ends=[z for z in cc if len(adj[z])==1]
            if not ends:
                if len(cc)!=n:valid=False
                else:row=None
            else:
                a,c=ends
                row[a],row[c]=c,a
        if valid:
            i=I[b][None if row is None else tuple(row)]
            out[i]=min(CAP,out.get(i,0)+1)
    return tuple(sorted(out.items()))

def selftest():
    # Glue two four-armed stars. The result has 6 vertices; there are 256 subsets.
    d,h=transport((0,)*5,((0,1),),4,(0,1,2,3))
    f,rows,_=product_kernel(d,d);g={};v=dict(h)
    for i,c in h:
        for j,z in rows[i]:
            g[z]=min(CAP,g.get(z,0)+c*v.get(j,0))
    res=tuple(sorted((i,c) for i,c in g.items() if c))
    exact=oracle(4,6,[(i,j) for i in range(4) for j in (4,5)])
    assert res==exact and f==(2,)*4
    # Sharpness replay at K5 with the boundary edge deferred.
    d,h=(0,)*5,((0,1),)
    for i in (4,3,2):
        ns=tuple(range(i))
        assert d[i]+len(ns)==4
        d,h=transport(d,h,i,ns)
    assert d==(3,3)
    ed=[e for e in combinations(range(5),2) if e!=(0,1)]
    exact=oracle(2,5,ed)
    assert h==exact==tuple(sorted(((I[2][(1,0)],6),(I[2][None],6))))
    # Corrupt one edge of this witness, retaining the claimed profile.
    def check_witness(edges):
        if oracle(2,5,edges)!=h:raise ValueError("wrong sharpness profile")
    check_witness(ed)
    try:check_witness(ed[:-1])
    except ValueError:pass
    else:raise AssertionError("corrupted witness accepted")

if __name__=='__main__':
    selftest()
    print("Processed orbit representatives by bag size:",closure())
    print("No live (3,3) two-terminal profile. K5 attains 6 using / 6 avoiding.")
