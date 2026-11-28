#!/usr/bin/env python3
"""Exact cross-checks for the uniform overlap theorem (the all-rank proof is in PROOF.md)."""

from itertools import combinations, combinations_with_replacement
from math import comb, gcd


def board_z(lam, mu):
    """Marked Motzkin model via height and a threshold on all chosen columns."""
    r = len(lam)
    m = r - 1
    hi = lam[1] - 1  # largest column of the board of 2-by-2 squares
    # Evaluate the gamma-polynomial at 2**bits; no carries are possible.
    # There are <=3**r paths and <=sum binom(m,k)binom(hi,k) placements.
    bits = (3**r * comb(hi + m, m)).bit_length()
    # v[h][c] includes placements all of whose columns are > c.
    v = [[1] * (hi + 1)]
    for j in range(1, r + 1):
        u = []
        for h in range(min(j, r-j) + 1):
            f = v[h].copy() if h < len(v) else [0] * (hi + 1)  # level step
            if h:  # up-step; weight 2**bits
                f = [a + (b << bits) for a, b in zip(f, v[h-1])]
            if h+1 < len(v):  # down-step
                f = [a + b for a, b in zip(f, v[h+1])]
            if h:
                # No rook, or a rook in an eligible column d > c with
                # all earlier columns > d. Accumulate the latter in 'tail'.
                low, high = mu[j-1]+1, lam[j]-1
                tail = 0
                for c in range(high, -1, -1):
                    old = f[c]
                    f[c] += tail
                    if c >= low:
                        tail += old
            u.append(f)
        v = u
    value, mask = v[0][0], (1 << bits) - 1
    z = [0] * (r + 1)
    for k in range(r//2 + 1):
        gamma = value & mask
        value >>= bits
        for a in range(r-2*k + 1):
            z[k+a] += gamma * comb(r-2*k, a)
    if value:
        raise ArithmeticError("unexpected gamma degree")
    return z


def flats_z(lam, mu):
    """Independent computation from bases, ranks and intervals in the flat lattice."""
    r = len(lam)
    n = r + lam[0]
    bases = [sum(1 << (b-1) for b in B) for B in combinations(range(1, n+1), r)
             if all(i + mu[-i] <= b <= i + lam[-i] for i, b in enumerate(B, 1))]
    rank = [max((a & b).bit_count() for b in bases) for a in range(1 << n)]
    flats = [a for a in range(1 << n)
             if all((a >> i) & 1 or rank[a | (1 << i)] > rank[a] for i in range(n))]
    # P for the contraction at each flat. The rank bound on P and the
    # palindromicity of Z uniquely recover the missing bottom summand.
    kl = {}
    for f in reversed(flats):  # every strict superset precedes f
        d = r - rank[f]
        if not d:
            kl[f] = [1]
            continue
        z = [0] * (d + 1)
        for g, p in kl.items():
            if f & g == f:
                for j, c in enumerate(p, rank[g]-rank[f]):
                    z[j] += c
        p = [z[d-j] - z[j] for j in range((d+1)//2)]
        kl[f] = p
        for j, val in enumerate(p):
            z[j] += val
        if z != z[::-1] or p[0] != 1:
            raise ArithmeticError("flat-lattice recursion")
        if f == 0:
            return z
    raise ValueError("expected a positive-rank loopless matroid")


def primitive(v):
    """Strip high zeros and divide by POSITIVE content only."""
    while v and not v[-1]:
        v.pop()
    if not v:
        return []
    g = gcd(*v)
    return [a//g for a in v]


def has_interlacer(f):
    """Positive-leading signed remainder chain: degrees r,r-1,...,0."""
    r = len(f)-1
    b = [comb(r-1, j)**2 for j in range(r)]
    a = f[:]
    while b:
        if a[-1] <= 0 or b[-1] <= 0 or len(a) != len(b)+1:
            return False
        if len(b) == 1:
            return True
        while len(a) >= len(b):
            d, high = len(a)-len(b), a[-1]
            a = [c * b[-1] for c in a]  # positive multiple of a
            for i, c in enumerate(b):
                a[i+d] -= high*c
            a = primitive(a)
        a, b = b, [-c for c in a]
    return False


def check_equal(label, a, b):
    if a != b:
        raise ValueError(f"{label}: {a} != {b}")


def main():
    straight = skew = 0
    # Every normalized connected positive shape of rank >=2 on at most 7 elements.
    for n in range(3, 8):
        for r in range(2, n):
            w = n-r
            for tail in combinations_with_replacement(range(1, w+1), r-1):
                lam = (w,) + tail[::-1]
                for prefix in combinations_with_replacement(range(w), r-1):
                    mu = prefix[::-1] + (0,)
                    if any(u >= v for u, v in zip(mu, lam[1:])):
                        continue
                    check_equal((lam, mu), board_z(lam, mu), flats_z(lam, mu))
                    if mu[0]:
                        skew += 1
                    else:
                        straight += 1
    print(f"Flat lattice = rook/path model: {straight} straight and {skew} skew shapes.")

    # Outside the theorem, D_3 does not strictly interlace the circuit polynomial.
    thin = board_z((1,)*4, (0,)*4)
    check_equal("circuit", thin, [1, 10, 20, 10, 1])
    check_equal("thin-board boundary", has_interlacer(thin), False)
    corrupt = thin[:]
    corrupt[2] += 1  # preserve symmetry, degree, endpoints and positivity
    try:
        check_equal("mutated witness", corrupt, flats_z((1,)*4, (0,)*4))
    except ValueError:
        pass
    else:
        raise AssertionError("mutation not detected")

    r = 36
    lam = tuple(30*(r-1) + (r-i)**2 for i in range(1, r+1))
    a = board_z(lam, (0,)*r)
    # A skew board at the same rank, equally thick overlaps but no common
    # column across all rows (the intervals slide 40 columns per row).
    mu = tuple(40*i for i in reversed(range(r)))
    lam_skew = tuple(u + 40 + 30*(r-1) for u in mu)
    b = board_z(lam_skew, mu)
    for label, z in [("Ferrers", a), ("skew", b), ("mixture", [p+2*q for p, q in zip(a,b)])]:
        check_equal(label + " symmetry", z, z[::-1])
        check_equal(label + " signed remainders", has_interlacer(z), True)
    print("Degree 36: exact strict D_35 interlacing for straight, skew and their 1:2 mixture.")
    print("Thin-board boundary and corrupted-coefficient rejection: OK.")


# Interval certificate for the signed renewal estimate. All divisions below are
# integer floor divisions (ceildiv rounds up). The array kernel uses int64;
# bounds justifying these products are also explained in PROOF.md.
from fractions import Fraction as Fr
from math import isqrt
import numpy as np

S = 1 << 27        # scale for nonnegative convolutions
F = 1 << 70        # scale for scalar polynomial evaluations
C = 1 << 20        # scale for coefficient ratios

def ceildiv(x, y):
    return -((-x)//y)

def leg_at(m, x):  # x exactly represented in units F
    """Saves up to degree m. Error at step k <= 3*k*(k+1)/(2*F)."""
    y = [F, x]
    for k in range(1, m):
        y.append(((2*k+1)*(x*y[-1]//F) - k*y[-2])//(k+1))
    return y

def atom_at(j, x, y):
    if j == 1:
        return x
    return (x*y[j-1]//F - y[j-2])//(2*j)

def mid_atoms(nbins, b, dmax, bup):
    # Represent a_j(mid) with error <= 4*(j+1)/F. From the center to
    # either end we use |a'_j|<=min(1,1/sqrt(j sin(theta)))/2.
    x, dx = F*(2*b+1)//(2*nbins), F//(2*nbins)
    assert (2*nbins)*dx == F
    y = leg_at(dmax,x)
    sinlo = isqrt(F*F-(x+dx)**2)
    pos, neg, tmid = [0], [0], [F, x]
    for j in range(1,dmax+1):
        if j > 1:
            tmid.append(2*x*tmid[-1]//F-tmid[-2])
        rad = dx if j == 1 else ceildiv(dx*F, 2*max(F,isqrt(j*sinlo*F)))
        v = atom_at(j,x,y)
        err = rad + 4*(j+1)
        pos.append(min(bup[j], max(0,ceildiv((v+err)*S,F))))
        neg.append(min(bup[j], max(0,ceildiv((err-v)*S,F))))
    return pos, neg, tmid, sinlo

def beta_fixed(K):
    # beta_j = [z^j](1-sqrt(1-z)). Propagate at high precision.
    low=[0,F//2]
    for j in range(2,K+1):low.append(low[-1]*(2*j-3)//(2*j))
    return ([2*v*S//F for v in low],
            [ceildiv(2*(v+j)*S,F) for j,v in enumerate(low)])

def renewal_down(seq):
    # f=1/(1-A/3), h=f^2. The input entries are in units S.
    a = np.array(seq,dtype=np.int64)[::-1].copy()
    m = len(a)-1
    h = np.zeros(m+1,dtype=np.int64)
    f = h.copy()
    assert sum(seq) <= 2*S+m+2
    f[0]=h[0]=S
    for j in range(1,m+1):
        v=a[m-j:m]
        f[j]=(v @ f[:j])//(3*S)
        h[j]=f[j]+(v @ h[:j])//(3*S)
    return h

def qsplit_ranges():
    p=320
    while p<12004:
        v=min(12003,p*26//25)
        yield p,v
        p=v+1
    yield p,None

def ratio_arrays(rank, count):
    # beta_(rank-d)/beta_rank, positive; at most 3 in the half range.
    if rank is None:return np.full(count+1,C,dtype='int64'),np.full(count+1,C,dtype='int64')
    l=u=F;ls=[C];us=[C]
    for j in range(count):
        a=2*(rank-j);b=a-3
        l=l*a//b;u=ceildiv(u*a,b)
        ls.append(l*C//F);us.append(ceildiv(u*C,F))
    return np.array(ls,dtype='int64'),np.array(us,dtype='int64')

def catalytic_upper(n):
    # Normalized total coefficient of b/(1-2b/3), b=1-sqrt(1-z).
    if n is None:return 9*S
    w=F;res=F
    for k in range(2,101):
        w=ceildiv(4*(n-k+1)*w,3*(2*n-k))
        res+=k*w
    return ceildiv(res*S,F)+1  # tail sum k*(2/3)^(k-1), k>100, < 1/S

def split_certificate():
    K,J,L,M = 6000,150,700,2400
    coarse,fine=512,4096
    blo,bup=beta_fixed(K)
    h0=renewal_down(blo)
    groups=[]
    for lo,hi in qsplit_ranges():
        D=min(K,(lo-1)//2)
        low,up=ratio_arrays(hi,D)
        cap=ratio_arrays(lo,J)[1]
        # P_hi - sum rho_(hi,d)*h0_d plus extra all-singleton term
        p=catalytic_upper(hi) - int(low @ h0[:D+1])//C
        assert 3*lo**2*S < 3**(lo-1)
        base=ceildiv(3*p,2)+1
        # Backward recurrence comparison with T_d throughout this range.
        margin=np.zeros(J+1,dtype=np.int64)
        product=F
        for d in range(1,J+1):
            if d>=2:product=ceildiv(product*(lo-d+2),lo-d-1)
            margin[d]=ceildiv(S*((lo-2+2*d)*product-(lo-2)*F),(lo-2)*F)
        groups.append((D,up[:min(D,M)+1],int(up[D]),base,cap,margin))
    # Bounds for coefficients of (1-q A)^(-2) separated by parity of
    # the number of negative factors, for the fine subintervals.
    # Use upper bounds on both signs; all entries are nonnegative.
    ap=[];am=[];tm=[];te=[]
    for i in range(fine):
        pp,nn,t,s=mid_atoms(fine,i,J,bup)
        ap.append(pp);am.append(nn)
        tm.append([z*S//F for z in t])
        # |T'_d| <= min(d^2,d/sin(theta)), center recurrence error <=d^2/F.
        te.append([ceildiv(min(d*d*F,d*F*F//max(s,1)+1)*S,2*fine*F)
                   +2 for d in range(J+1)])
    ap=np.array(ap,dtype='int64').T.copy();am=np.array(am,dtype='int64').T.copy()
    assert int((ap+am).sum(axis=0).max())<2*S+S//100
    tm=np.array(tm,dtype='int64').T.copy();te=np.array(te,dtype='int64').T.copy()
    fp=np.zeros_like(ap);fm=np.zeros_like(ap);hp=np.zeros_like(ap);hm=np.zeros_like(ap)
    fp[0]=hp[0]=S
    dc=3*S
    for d in range(1,J+1):
        A=ap[d:0:-1];B=am[d:0:-1]
        fp[d]=((A*fp[:d]+B*fm[:d]).sum(axis=0)+dc-1)//dc
        fm[d]=((A*fm[:d]+B*fp[:d]).sum(axis=0)+dc-1)//dc
        hp[d]=fp[d]+((A*hp[:d]+B*hm[:d]).sum(axis=0)+dc-1)//dc
        hm[d]=fm[d]+((A*hm[:d]+B*hp[:d]).sum(axis=0)+dc-1)//dc
    rest=np.empty((len(groups),coarse),dtype=np.int64)
    # One costlier nonnegative convolution per COARSE interval.
    for i in range(coarse):
        pp,nn,t,s=mid_atoms(coarse,i,L,bup)
        env=[max(a,b) for a,b in zip(pp,nn)]+bup[L+1:M+1]
        h=renewal_down(env)
        # 2*sum_{j>M}beta_j=2*binom(2M,M)/4^M=2*(2M-1)*beta_M.
        # Use the exact binomial, not a rounded recurrence, for this tail.
        sn=(sum(env)+ceildiv(2*S*comb(2*M,M),4**M))
        assert sn<=2*S+M+1
        mass=ceildiv(9*S**3,(3*S-sn)**2)
        unseen=mass-int(h.sum())
        for k,(D,up,upD,base,cap,err) in enumerate(groups):
            j=min(D,M)
            add=ceildiv(int(up[J+1:j+1] @ h[J+1:j+1])
                         +upD*(20*M+(unseen if D>M else 0)),C)
            rest[k,i]=base+ceildiv(3*add,2)
    peak=0
    for i,(D,up,upD,base,cap,err) in enumerate(groups):
        tol=err[:,None]+te
        c=(3*cap*S+2*C-1)//(2*C)
        # R_d may have either sign. Its sign is shared by all compositions
        # of the small length d, so take max, not sum.
        rpos=np.maximum(0,np.minimum(c[:,None],tm+tol))
        rneg=np.maximum(0,np.minimum(c[:,None],tol-tm))
        mass=np.maximum(rpos*hm,rneg*hp)[1:]
        row=np.repeat(rest[i],fine//coarse)+(mass.sum(axis=0)+S-1)//S
        peak=max(peak,int(row.max()))
        if int(row.max())>=S:
            raise ArithmeticError(("large-r sign budget",i,int(row.argmax()),int(row.max()),S))
    print(f"All ranks >=320: negative error <= {peak}/{S} < 1 ({len(groups)} rank ranges).")



def nodes(n,derivative=False):
    """Integer Newton suggests test points; Legendre brackets are certified.
    For derivative=True only the ordered rational points themselves are used."""
    degree=n-int(derivative)
    ans=[0] if degree%2 else []
    dx=F//(1<<40)
    for k in reversed(range(1,degree//2+1)):
        if derivative:
            arg=F*355*(4*k+1)//(113*(4*n+2))
        else:
            arg=F*355*(4*k-1)//(113*(4*n+2))
        term=x=F
        for j in range(1,17):
            term=-(term*arg*arg//(F*F*(2*j-1)*2*j))
            x+=term
        for _ in range(6):
            y=leg_at(n,x)
            der=n*(y[n-1]*F-x*y[n])*F//(F*F-x*x)
            if derivative:
                second=(2*x*der-n*(n+1)*y[n]*F)*F//(F*F-x*x)
                x-=der*F//second
            else:
                x-=y[n]*F//der
        if not 0<x-dx<x+dx<F or (ans and x-ans[-1]<=2*dx):
            raise ArithmeticError("unordered root proposals")
        if not derivative:
            left,right=(leg_at(n,x+b)[-1] for b in (-dx,dx))
            if min(abs(left),abs(right))<=3*n*(n+1) or left*right>=0:
                raise ArithmeticError("unproved Legendre bracket")
        ans.append(x)
    return ans

def small_ranks(top=319):
    """All possible cut weights are bounded, not a sample of diagrams."""
    worst=0
    for r in range(2,top+1):
        m=r-1
        pos=[];neg=[];final=[];dx=F//(1<<40)
        for x in nodes(m):
            y=leg_at(r,x);ap=[0];am=[0]
            for i in range(1,r+1):
                z=atom_at(i,x,y);er=4*(i+1)+dx
                ap.append(max(0,ceildiv((z+er)*S,F)))
                am.append(max(0,ceildiv((er-z)*S,F)))
            pos.append(ap);neg.append(am)
            if abs(z)-er <= F//S: raise ArithmeticError("primitive endpoint uncertainty")
            final.append((1 if z>0 else -1)*((abs(z)-er)*S//F))
        A=np.array(pos,dtype='int64').T.copy();B=np.array(neg,dtype='int64').T.copy()
        assert int((A+B).sum(axis=0).max()) < 19*S//10
        Fp=np.zeros_like(A);Fn=np.zeros_like(A)
        # For a straight board with W>=m, p(T)<=1/2*((m-1)/(2m-1))^(d-1).
        # Also cover all q<=1/3 skew inputs for the all-rank theorem.
        num,den=max([(1,3),(m-1,2*m-1)],key=lambda pair:Fr(*pair))
        for j in range(1,r+1):
            U=A[j-1:0:-1];V=B[j-1:0:-1]
            plus=((U*Fp[1:j]+V*Fn[1:j]).sum(axis=0)+S-1)//S
            minus=((U*Fn[1:j]+V*Fp[1:j]).sum(axis=0)+S-1)//S
            Fp[j]=A[j]+(num*plus+den-1)//den
            Fn[j]=B[j]+(num*minus+den-1)//den
        for i,base in enumerate(final):
            if not base:raise ArithmeticError("zero primitive")
            # Both estimates use at most den/(2*num) times the opposite sign.
            err=int(Fn[r,i] if base>0 else Fp[r,i])
            if den*err>=2*num*abs(base):
                raise ArithmeticError(("small ranks",r,i,den*err,2*num*abs(base)))
            worst=max(worst,ceildiv(1000000*den*err,2*num*abs(base)))
    print("Ranks 2..%d: straight square width >=r-1 and q<=1/3 skew; error <= %d/1000000."%(top,worst))

def thin_ranks(top=128):
    total=0
    for r in range(2,top+1):
        m=r-1
        I=np.arange(1,r)[:,None];J=I.T
        pairs=I<J
        for index,x in enumerate(nodes(r,True)):
            # b_j=L'_(j+1)*2/((j+1)(j+2)) is the normalized unpinned path sum.
            v=[F,x]
            for j in range(1,r):
                v.append(((2*j+3)*(x*v[-1]//F)-j*v[-2])//(j+3))
            assert 3*r*(r+1)*S<F
            v=np.array([a*S//F for a in v],dtype='int64') # error <2 units
            sign=-1 if (len(range(1,(m//2)+1)) + (m%2)-index)%2 else 1
            # At the largest positive node the expected sign is negative.
            target=sign*v[r]
            if target<=2:raise ArithmeticError("empty-list sign")
            pr=v[1:r]*v[-2:0:-1]//S
            one=sign*(v[r]-pr)-8
            if (np.cumsum(one)<=0).any():raise ArithmeticError("one deadline")
            trip=((v[I]*v[np.maximum(0,J-I)]//S)*v[r-J])//S
            two=sign*(v[r]-pr[:,None]-pr[None,:]+trip)-24
            sums=np.cumsum(np.cumsum(np.where(pairs,two,0),axis=0),axis=1)
            if r>2 and (sums[:,1:]<=0).any():raise ArithmeticError(("two deadlines",r,index))
            if 4 <= r <= 64:
                # Accumulate the next mandatory cut k. K_(r,I+k) =
                # K_(r,I) - K_(k,I)*B_(r-k) for each pair I below k.
                acc=np.zeros((m,m),dtype="int64")
                for k in range(3,r):
                    h=k-1
                    lpr=v[1:k]*v[k-1:0:-1]//S
                    local=(v[k]-lpr[:,None]-lpr[None,:]
                           +((v[I[:h]]*v[np.maximum(0,J[:,:h]-I[:h])]//S)*v[k-J[:,:h]])//S)
                    kr=two[:h,:h]+24-sign*(local*v[r-k]//S)-64
                    pref=np.cumsum(np.cumsum(np.where(pairs[:h,:h],kr,0),axis=0),axis=1)
                    pick=np.minimum(np.arange(m),h-1)
                    acc += pref[pick[:,None],pick[None,:]]
                    if (acc[:,1:]<=0).any():
                        raise ArithmeticError(("three deadlines",r,index,k))
        # Empty board and ordered column heights 1<=a<=b<=m, and singles.
        total+=1+m+m*(m+1)//2
    print(f"Ranks 2..64: {comb(66,4)} further three-column profiles.")
    print(f"Ranks 2..{top}: {total} thin square-board profiles, all column activities.")


def rectangle_check():
    for w, want in [(5,False),(7,True)]:
        z=board_z((w+1,)*64,(0,)*64)
        check_equal(("uniform, rank 64, square width",w),has_interlacer(z),want)
    print("Uniform rank 64, Legendre interlacer: width 5 no, width 7 yes.")


if __name__ == "__main__":
    main()
    rectangle_check()
    split_certificate()
    small_ranks()
    thin_ranks()
