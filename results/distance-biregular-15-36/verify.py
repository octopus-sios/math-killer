#!/usr/bin/env python3
"""Exact finite checks for PROOF.md; no imports beyond the standard library."""
from collections import defaultdict
from itertools import combinations, product


def require(cond):
    if not cond:
        raise ValueError("check failed")


def moments(k):
    # g of order 3 has k=0 or 1 cycles of positions.
    # Among its fixed positions, a have 3 fixed letters, b have 6.
    result = set()
    n = 15 - 3*k
    for a in range(n+1):
        for b in range(n-a+1):
            s = 3*a+6*b
            q = 9*a+36*b
            for fixed in range(0,217,3):
                if fixed and a+b != n:
                    continue
                # m_j = number of NONFIXED words with j fixed letters
                # outside the k cycles. If k=0, m1=m2=0.
                for m3 in range(0,217-fixed,3):
                    m2 = (6*(s*s-q) - n*(n-1)*fixed - 6*m3)//2
                    m1 = 36*s-n*fixed-3*m3-2*m2
                    m0 = 216-fixed-m1-m2-m3
                    m = (m0,m1,m2,m3)
                    if any(c < 0 or (c and not (b <= j <= a+b))
                           for j,c in enumerate(m)):
                        continue
                    if m1 or (not k and m2):
                        continue
                    if k:
                        # T all equal; m2 exactly the two-equal words.
                        # Each such word has exactly 2 fixed letters elsewhere.
                        t = (108-m2)//3
                        if not fixed <= t <= fixed+m0:
                            continue
                    result.add((a,b,fixed,m0,m2,m3))
    return result


def group(e):
    # tuples for p^x q^y z^t, qp=pqz, p^3=z^e
    G = list(product(range(3), repeat=3))
    def mul(a,b):
        x,y,t = a
        i,j,k = b
        return ((x+i)%3, (y+j)%3, (t+k+y*i+e*((x+i)//3))%3)
    def pw(x,i):
        r = G[0]
        for _ in range(i):
            r = mul(r,x)
        return r
    inv = {g:next(h for h in G if mul(g,h)==G[0]) for g in G}
    require(all(mul(inv[g],g)==G[0] for g in G))
    require(all(mul(mul(a,b),c)==mul(a,mul(b,c))
                for a,b,c in product(G,repeat=3)))
    reps = [g for g in G if g < inv[g]]
    require(len(reps)==13)
    # A component has two signs; each is a coset action on 3*d flags,
    # grouped into d consecutive triples above the d positions.
    def component(cosets):
        idx = {x:i for i,B in enumerate(cosets) for x in B}
        require(len(idx)==27 and sum(map(len,cosets))==27)
        perms = []
        for g in reps:
            p = [idx[mul(g,B[0])] for B in cosets]
            require(all(idx[mul(g,x)]==p[i] for i,B in enumerate(cosets) for x in B))
            require(sorted(p)==list(range(len(cosets))))
            require(all(p[i]//3==p[i-i%3]//3 for i in p))
            perms.append(p)
        return perms
    big = component([[(x,y,t)] for x,t,y in product(range(3),repeat=3)])
    # d=3: D=<h,z>, K=<hz^l> or K=<z> (l=3).
    P,Q = (1,0,0),(0,1,0)
    little = []
    for h in ([Q] if e else [Q,P,(1,1,0),(1,2,0)]):
        u = P if h==Q else Q
        choices = []
        for l in range(4):
            K = (0,0,1) if l==3 else (h[0],h[1],l)
            v = h if l==3 else (0,0,1)
            B = [[mul(mul(pw(u,i),pw(v,j)),pw(K,k)) for k in range(3)]
                 for i,j in product(range(3),repeat=2)]
            choices.append(component(B))
        for l,r in product(range(4),repeat=2):
            if (l,r)!=(3,3):
                little.append(((choices[l],choices[r]),l!=3 and r!=3))
    return (big,big),little


def hit(W,A):
    # W[i] = sign*3 + local letter
    flags = [(x//3,3*i+x%3) for i,x in enumerate(W)]
    return tuple(sum(flags[t//3]==(s,t) for s,r in flags
                     for t in (A[s][j][r],)) for j in range(13))


def check_word(blocks):
    # Directly count intersections of the selected flags and their translates.
    # Inverse pairs give identical counts.
    for j in range(13):
        n = 0
        for W,A in blocks:
            R = {(x//3,3*i+x%3) for i,x in enumerate(W)}
            n += len(R & {(s,A[s][j][r]) for s,r in R})
        require(n in (0,3))


def test(e):
    big,little = group(e)
    small = {}
    strong = set()
    for A,full in little:
        for W in product(range(6),repeat=3):
            h = hit(W,A)
            extreme = len({x//3 for x in W})==1
            require(sum(h)==(12 if extreme else 6))
            if full:
                strong.add(h)
            small[h] = (W,A)
    add = defaultdict(dict)
    for a,b in product(strong,small):
        v = tuple(x+y for x,y in zip(a,b))
        if max(v)<=3:
            add[tuple(-x%3 for x in v)][v] = (a,b)
    lengths = set()
    checked = 0
    count = 0
    control = None
    for i,j in combinations(range(1,9),2):
        base = [0 if k in (0,i,j) else 3 for k in range(9)]
        idx = base.index(3)
        for tail in product(range(3),repeat=7):
            W = base.copy()
            it = iter(tail)
            for k in range(1,9):
                if k!=idx:
                    W[k] += next(it)
            checked += 1
            h = hit(W,big)
            require(sum(h)==18)
            if max(h)>3:
                continue
            ok = False
            for v,(a,b) in add.get(tuple(x%3 for x in h),{}).items():
                if all(x+y<=3 for x,y in zip(h,v)):
                    ok = True
                    lengths.add((sum(a)==12)+(sum(b)==12))
                    if control is None:
                        control = [(W,big),small[a],small[b]]
                        check_word(control)
            count += ok
    require(checked==61236 and count==(162,54)[e] and lengths=={1-e})
    # An admissible one-orbit pattern must actually be rejected after damage.
    require(control is not None)
    for i,x in enumerate(control[0][0]):
        W = control[0][0].copy()
        W[i] = (x+1)%6
        try:
            check_word([(W,big)]+control[1:])
        except ValueError:
            print("e =",e,"big patterns checked:",checked,"surviving:",count,
                  "possible #extremes:",lengths,"mutation rejected at",i)
            return
    raise ValueError("no mutation rejected")



# Additional finite checks for the action on the 90 blocks.
from itertools import permutations


def checks(n, twist=0):
    # A_5 x C_3 (both stabilizer types) or A_6.
    def compose(p,q):
        return tuple(p[i] for i in q)

    def even(p):
        return sum(x > y for i,x in enumerate(p) for y in p[i+1:])%2 == 0

    G = [(p,i) for p in permutations(range(n)) if even(p)
         for i in (range(3) if n==5 else range(1))]
    idx = {g:i for i,g in enumerate(G)}
    mul = [[idx[compose(p,q),(i+j)%3] for q,j in G] for p,i in G]
    if n==5:
        v = idx[(0,2,1,4,3),0]
        F = {0,v}
        # In A_4 fixing 0, the quotient C_3 permutes three matchings.
        def image(p):
            x = p[2] if p[1]==1 else p[1] if p[2]==1 else 9-p[1]-p[2]
            # matching {p[1],p[2]} | {p[3],p[4]}; find partner of 1
            return (x-2)%3
        D = {k for k,(p,i) in enumerate(G) if p[0]==0 and i==twist*image(p)}
    else:
        v = idx[(1,2,3,4,0,5),0]
        D = {k for k,(p,_) in enumerate(G) if set(p[:2])=={0,1}}
        F = {k for k in D if G[k][0][:2]==(0,1) and
             (k==0 or all(G[k][0][i]!=i for i in range(2,6)))}

    # Flags gF map to positions gD. Use least coset representatives.
    def cosets(J,size):
        c = [min(row[j] for j in J) for row in mul]
        require(0 in J and len(set(c))==size and len(J)*size==len(G))
        require(all(mul[a][b] in J for a,b in product(J,repeat=2)))
        return c
    flag = cosets(F,90)
    pos = cosets(D,15)
    require(F<=D)
    letters = {i:[j for j in sorted(set(flag)) if pos[j]==i] for i in set(pos)}
    # Number each flag by its least representative itself; subsets as bit masks.
    def cycles(c,start):
        seq = [start]
        while c[mul[v][seq[-1]]]!=start:
            seq.append(c[mul[v][seq[-1]]])
        return seq
    sections = []
    for i in sorted(letters):
        cyc = cycles(pos,i)
        if i==min(cyc):
            parts = [cycles(flag,j) for j in letters[i]]
            sections.append([s for s in parts if len(s)==len(cyc)])
    # Precompute all translates of each possible piece of a word.
    masks = [[ [sum(1<<flag[row[j]] for j in piece) for row in mul]
               for piece in s] for s in sections]
    count = survivors = 0
    control = None
    for word in product(*masks):
        count += 1
        W = sum(p[0] for p in word)
        require(W.bit_count()==15)
        if all((W & sum(p[g] for p in word)).bit_count() in (0,3,15)
               for g in range(1,len(G))):
            survivors += 1
            control = W
    require((count,survivors)==((373248,4) if n==5 else (216,0)))
    if control:
        def good(U):
            return all(len(U & {flag[row[x]] for x in U}) in (0,3,15)
                       for row in mul)
        U = {j for j in set(flag) if control>>j&1}
        require(good(U))
        x = min(U)
        require(any(not good((U-{x})|{y}) for y in letters[pos[x]] if y!=x))
    print("action:",n,twist,"fixed words tested:",count,"surviving:",survivors)


if __name__=="__main__":
    for k in (0,1):
        print(k,sorted(moments(k)))
    for e in (0,1):
        test(e)
    checks(5)
    checks(5,1)
    checks(6)
