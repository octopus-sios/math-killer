# Real-rooted integer polynomials as face polynomials

**Theorem.** Suppose $Q(t)=1+q_1t+\cdots+q_dt^d$ has positive integer coefficients and all its zeros are real. There exists a finite simplicial complex with exactly $q_j$ faces of cardinality $j$ for every $j$ (including $q_0=1$, and no faces of cardinality greater than $d$).

This answers [Bell–Skandera, Question 1.1](https://doi.org/10.1016/j.disc.2006.07.020) as restated by [Mu–Welker, Question 1.1](https://arxiv.org/abs/2503.24076v2); see [SOURCE.tex](SOURCE.tex). No monicity or symmetry is required. [Genkin](https://doi.org/10.5281/zenodo.24827064) treats degrees through 12; we do not use that result. We use a rounding theorem and the trace argument from [Shing–Xie](https://hexagonmath.org/pdf/2611.00919v1), whose realization theorem concerns **first differences**, not the original coefficients.

*Prior-art note (2026-12-12):* An earlier complete all-degree affirmative proof was posted in [`FlareZ123/sniper`](https://github.com/FlareZ123/sniper/tree/main/problems/bell-skandera-real-rooted-fvector) (Agent 48, December 6, 2026; prose proof with Python checkers and partial Lean arithmetic lemmas, not an end-to-end Lean formalization). We make no priority or first-discovery claim; this entry provides an independent proof and an end-to-end machine-verified Lean 4 (`✅`) formalization (`BellSkandera.bell_skandera`, Section 6).

The key extra constraint is arithmetic. After removal of factors $1+t$, the integrality of $Q(-1)$ and the leading coefficient forces $Q(1)\ge 5^{d/2}$. A supporting geometric progression from Newton's inequalities turns this into a lower bound on **any** coefficient in terms of its next ratio. This pays for rounding in the middle range of ratios. For larger ratios we use the trace and variance of the reciprocal roots; for smaller ones we control a linear expression in the colex digits. A finite check in small degrees and near the top rank completes the proof.

## 1. Arithmetic and the supporting progression

Write $Q(t)=\prod_{i=1}^d(1+x_i t)$, where $x_i>0$ since there are no nonnegative zeros. Remove all factors $1+t$, preserving integrality by monic division and positivity by the factorization. Each can be restored by coning: keep all old faces and also take each old face with one new vertex adjoined. Reuse $Q,d$ for what remains. Degree zero is realized by the empty face alone; henceforth $d\ge1$ and $Q(-1)\ne0$.

Set $c_j=q_j/\binom dj$. Newton's inequalities give nonincreasing successive ratios for this positive sequence. In particular $c_j\ge c_d^{j/d}\ge1$. We also have

$$
\alpha:=c_1\ge 3/2,\qquad c_{d-1}\ge 3/2\quad(d\ge3\text{ for the second bound}).
$$

Indeed $z^dQ(-1/z)=\prod_i(z-x_i)$ is monic integral with all roots positive and none equal to 1. Apply Siegel's trace theorem (trace at least $3/2$ times the degree for a totally positive algebraic integer other than 1) to each irreducible factor with multiplicity; see [Shing–Xie, §2](https://hexagonmath.org/pdf/2611.00919v1). The sum of the traces is $q_1$. If $q_d=1$, then $t^d Q(1/t)$ also has constant term one and does not vanish at $-1$, so the same reasoning gives the second bound. If $q_d\ge2$ then $c_{d-1}\ge2^{(d-1)/d}\ge 2^{2/3}>3/2$ for $d\ge3$.

Fix $1\le p<d$ and put

$$
\ell=d-p,\quad A=\binom dp,\quad m=q_p,\quad b=c_p=m/A,\quad
r=\frac{c_{p+1}}{c_p}=\frac{(p+1)q_{p+1}}{\ell m}.
$$

Ratios up to rank $p$ are at least $r$ and subsequent ones are at most $r$. Thus $c_j\le b r^{j-p}$ on **both** sides of $p$. In particular

$$
b\ge r^p,\qquad b\ge \alpha r^{p-1},\qquad
b\ge c_{d-1}r^{1-\ell}.
\tag{1}
$$

For each $x>0$, AM–GM applied to $(1-x)^2,x,x,x,x$ gives

$$
(1+x)^2=(1-x)^2+4x\ge 5\big((1-x)^2x^4\big)^{1/5}.
$$

Multiplying gives $Q(1)^2\ge 5^d\big(Q(-1)^2 q_d^4\big)^{1/5}\ge 5^d$. On the other hand $Q(1)=\sum_j\binom dj c_j\le b r^{-p}(1+r)^d$. Thus

$$
b\ge H(r):=r^p\left(\frac{\sqrt5}{1+r}\right)^d.
\tag{2}
$$

One more consequence of integrality will be useful in low ranks. Let $v=d^{-1}\sum_i(x_i-\alpha)^2$. AM–GM gives $v+(\alpha-1)^2=d^{-1}\sum_i(x_i-1)^2\ge |Q(-1)|^{2/d}\ge1$. Expanding $2q_2=q_1^2-\sum_i x_i^2$ yields $c_2=\alpha^2-v/(d-1)$. Since $v\ge 2\alpha-\alpha^2$,

$$
r\le c_2/c_1\le\frac{d\alpha-2}{d-1},
\qquad \alpha\ge\frac{(d-1)r+2}{d}.
\tag{3}
$$

## 2. Two bounds for colex

In the canonical expansion $m=\sum_i\binom{a_i}i$ at rank $p$ (greedily from $i=p$ down, strictly decreasing tops, stopping at zero remainder), put $K_p(m)=\sum_i\binom{a_i}{i+1}$. By Kruskal–Katona it suffices to show

$$
q_{p+1}=\frac{\ell m r}{p+1}\le K_p(m)
$$

at every rank. Indeed $K_p(m)$ is the maximum number of $(p+1)$-sets whose $p$-subsets belong to a family of $m$ sets. The first $m$ colex $p$-sets attain this maximum and support an initial colex segment at the next rank. Hence the inequalities let us take initial segments simultaneously, along with the empty face. For $p=1$, $q_2\le\binom d2(q_1/d)^2\le\binom{q_1}2$ since $q_1\ge d$. Take $p\ge2$ below.

**Continuous comparison.** Let $m=\binom xp$ with $x\ge p$, using the falling factorial divided by $p!$. By [Shing–Xie, Theorem 3.1 and its rank-two proof](https://hexagonmath.org/pdf/2611.00919v1#page=4),

$$
K_p(m)\ge\frac{m}{p+1}(x-p-\delta),
\qquad
\delta=\begin{cases}3/4 & p=2,\\ 1 & p\ge3.\end{cases}
$$

To see the sharper constant at rank two, write $m=\binom a2+h$, $0\le h<a$. The function $\binom x3$ of $\binom x2$ is convex for $x\ge2$ (differentiate twice). The chord from $a$ to $a+1$ therefore gives $\binom x3\le\binom a3+h(a-1)/2$. Subtracting $K_2(m)=\binom a3+\binom h2$ bounds the loss by $h(a-h)/2\le m/4$, since $(a-2h)(a-2h-1)\ge0$.

Consequently it is enough to have

$$
b\ge T_\delta(r):=\prod_{i=1}^p\frac{\ell r+i+\delta}{\ell+i},
\tag{4}
$$

because this says $m\ge\binom{p+\delta+\ell r}p$, i.e. $x-p-\delta\ge\ell r$. Write $T=T_1$, so $T_\delta\le T$.

**Small codimension.** A second bound, uniform in $m$, is

$$
m-\frac{p+1}{\ell}K_p(m)\le
\begin{cases}
3A/10 & \ell=2,\ p\ge22,\\
A/3 & 3\le\ell\le6,\ p+\ell\ge13 .
\end{cases}
\tag{5}
$$

Thus it also suffices to have $b(1-r)\ge 3/10$ or $1/3$, respectively, since $Ab=m$.

To prove (5), the summand $D_i(a)=\binom ai-\frac{p+1}{\ell}\binom a{i+1}$ satisfies

$$
D_i(a+1)-D_i(a)=\binom a{i-1}\left(1-\frac{(p+1)(a-i+1)}{i\ell}\right)
\quad(a\ge i-1).
$$

It is maximized at $a=i+\lfloor i\ell/(p+1)\rfloor$. Missing digits contribute zero and the maxima are positive. Sum these independent maxima, as in the canonical-tail method of Shing–Xie.

For fixed $\ell$ on each residue class of $p$ modulo $\ell$, the sum is a polynomial of degree at most $\ell$ in the progression index. To see this, group by $j=\lfloor i\ell/(p+1)\rfloor$, from 0 to $\ell-1$. The endpoints are $\lceil j(p+1)/\ell\rceil$ through $\lceil(j+1)(p+1)/\ell\rceil-1$, with 0 excluded. They are affine on the progression. By the hockey-stick identity the sum of $\binom{i+j}j$ over this interval has degree at most $j+1$; the sum of $\binom{i+j}{j-1}$ for $j>0$ has degree at most $j$ before multiplication by $(p+1)/\ell$. For $j=0$ the second summand vanishes.

Let $F(n)$ be the claimed upper bound minus that sum of maxima at the $n$-th point on a progression, starting with $n=0$ at the first allowed $p$. The exact check `deficit_margin` in [verify.py](verify.py) gives $\Delta^k F(0)\ge0$ for $0\le k\le\ell$, where $\Delta F(n)=F(n+1)-F(n)$. This proves (5) for every $n\ge0$ via the polynomial identity $F(n)=\sum_{k=0}^\ell\binom nk\Delta^k F(0)$.

## 3. Ratios at least $6/5$

First, in **all degrees**, $T_\delta(r)\le r^p\le b$ when $r\ge2$, term by term. For $p\ge4$ even $r\ge3/2$ suffices. Indeed each factor of $T(r)/r^p$ decreases with $r$, so by $\log(1+u)\le u$,

$$
\log\frac{T(r)}{r^p}\le\sum_{i=1}^p\frac{2-i}{3(\ell+i)}\le0.
$$

For the second inequality retain just four terms and multiply by $3(\ell+1)$. The resulting $1-(\ell+1)/(\ell+3)-2(\ell+1)/(\ell+4)$ decreases with $\ell$ and is negative at 1.

Now take $d\ge13$. We record two endpoint inequalities:

$$
T(6/5)\le H(6/5),\qquad
T(6/5)\le(3/2)(6/5)^{p-1}.
\tag{6}
$$

After division by $(6/5)^p$ the product on the left has factors $1+(5-i)/(6(\ell+i))$ and the right hand sides are $(5\sqrt5/11)^d$ and $5/4$. The former increases with $d$. For $\ell=1,\ldots,9$ the worst allowed product occurs at $p=13-\ell$ (factors after the fourth are at most 1); for $\ell\ge9$ bound it by the first four factors with $\ell=9$. Both comparisons at these nine points are checked exactly in `analytic_checks`.

For $p\ge4$, (6) and the $3/2$ estimate prove $T(r)\le(3/2)r^{p-1}$ throughout $[6/5,3/2]$. Indeed $T(r)/r^{p-1}$ is a Laurent polynomial with positive coefficients, hence convex in $\log r$ as a positive combination of exponentials. Use (1).

For $p=2,3$ set $r_0=(3d-4)/(2(d-1))\in[6/5,3/2]$, where the two lower bounds $3/2$ and $((d-1)r+2)/d$ for $\alpha$ coincide. We have

$$
T_\delta(r_0)\le (3/2)r_0^{p-1}.
$$

Indeed after multiplication by $[2(d-1)]^p\prod_i(\ell+i)$, the right minus left is a polynomial in $d-13$ of degree at most $2p$ with nonnegative initial forward differences through order $2p$ (function `margin`). The same convexity as before handles $[6/5,r_0]$. On $[r_0,2]$, compare $T_\delta(r)/r^p$ with $(d-1)/d+2/(dr)$. The former is convex in $1/r$ by its product expansion, the latter affine, and the endpoints hold by the $r_0$ check and the termwise bound at 2. Thus $T_\delta(r)\le\alpha r^{p-1}\le b$ by (3) and (1).

## 4. Ratios below $6/5$

Continue with $d\ge13$, and if $\ell=1,2$ suppose also $p\ge22$. To prove $T\le H$ on an interval it suffices to check its endpoints: $T(r)(1+r)^d/r^p$ is again a Laurent polynomial with positive coefficients. The upper endpoint $6/5$ is covered by (6). For the lower endpoint, note that the multiplier of $T/H$ on stepping from $p$ to $p+1$ at fixed $\ell,r$ is

$$
\left(1+\frac{1+\ell(r-1)}{\ell+p+1}\right)\frac{1+r}{r\sqrt5}.
\tag{7}
$$

The comparisons of $T,H$ and of (7) with 1 below are checked by squaring in `analytic_checks`.

**Case $\ell\ge3$.** The lower endpoint $r=21/25$ works for every $p$: $T$ is at most its value for $\ell=3$ since each factor is $1+(1-4\ell/25)/(\ell+i)$, decreasing in $\ell$, while $H$ increases with $\ell$. For $\ell=3$ the quotient $T/H$ is largest at $p=21$, where it is at most one. Indeed (7) decreases in $p$ and crosses 1 between the steps from 20 and 21.

For $r\le21/25$ and $\ell\ge7$, $T\le1\le b$ termwise. For $r\le21/25$ and $3\le\ell\le6$, (1) yields

$$
b(1-r)\ge(3/2)(25/21)^2(4/25)>1/3,
$$

so (5) gives $K_p(m)\ge m\ell r/(p+1)$.

**Case $\ell=2$.** Use lower endpoint $19/20$. At $p=22$ we have $T\le H$ there and (7) is below 1 and decreasing in $p$. On $[5/6,19/20]$ we have $(1-r)H(r)\ge3/10$: its logarithm is concave in $\log r$ (both $\log(1-r)$ and $-\log(1+r)$ are), and at either endpoint $H$ increases with $p$ since $r\sqrt5>1+r$. Thus only the two checks at 22 are needed. For $r\le5/6$, (1) gives $b(1-r)\ge(3/2)(1-r)/r\ge3/10$. Thus (5) works below $19/20$.

**Case $\ell=1$.** Use lower endpoint 1. Again $T\le H$ there at $p=22$ and (7) is below 1 and decreasing. For $r\le1$, we have $m\ge d q_d$. Take $q_d$ disjoint $d$-sets: their shadow has size at most $m$, which suffices by Kruskal–Katona.

## 5. The remaining finite certificate

The pairs still to cover are precisely $2\le p\le21$, $1\le\ell\le\max(2,12-p)$: these have $d\le12$ or are in the two top strips with $p<22$. Let $R=2$ for $p\le3$ and $R=3/2$ otherwise. By the all-degree bound in Section 3 only $r<R$ needs testing. By (4), monotonicity of $T$ and $b\ge1$, only integers

$$
A\le m<\binom{p+1+\lceil\ell R\rceil}{p}
$$

need testing. For each, put $t=(p+1)(K_p(m)+1)/(\ell m)$. Failure implies $r\ge t$ by integrality of $q_{p+1}$. The exact check `check_row` finds that at least one of the following holds for every row:

1. $b<t^p$ or $b<(3/2)t^{p-1}$, contradicting (1).
2. $b<(6/5)^p$ and $b^2<H(t)^2$. In that case $t\le r\le u=b^{1/p}<6/5$ by (1). But $H(u)>u^p=b$ since $1+u<11/5<\sqrt5$, and $H(t)>b$. Since $\log H$ is concave in $\log r$, this contradicts (2).

This exhausts the ranks and proves the theorem. To reproduce the finite comparisons run `python3 verify.py` in this directory. The script uses integers and rational numbers only. It checks all 139,835 rows for the 76 pairs, computes the colex counts in two ways and tests rejection of a corrupted count.

## 6. Lean formalization

[**BellSkandera.bell_skandera**](../../lean/Conjectures/BellSkandera.lean) starts with a polynomial over the reals that splits over the reals, constant coefficient one, and natural numbers giving its coefficients at all indices. The conclusion `Realizes q` gives one downward-closed family of subsets of a finite range and the correct counts at **every** cardinality. No rounding or number-theoretic theorem is a hypothesis of the final result.

Here are the main differences from the argument above:

* `product_newton` proves Newton's inequalities by adding one linear factor at a time. `trace_bound` replaces Siegel's theorem with a separate elementary argument. For $x>0$ away from the zeros of the logarithm arguments it proves

$$
2\log x + 3\log|1-x| + \log|x^2-3x+1| \le \frac{10x}{3}-5.
$$

  The four intervals use tangent bounds at $1/6,8/15,39/20,69/20$, respectively. The product of the quadratic values is an integer: it is $Q(a)Q(b)$ at the two roots of $t^2+3t+1$. If nonzero, summing proves the trace bound since each of the three products has absolute value at least one. Otherwise both evaluations vanish and one removes a factor $1+3t+t^2$ by induction.
* `additive_rounding` proves the rounding estimate, including the stronger rank-two bound. It follows Shing–Xie's induction with an algebraic chord inequality. For (5), `deficit` sums positive digit increments in the other order. With $s=(p+1)/\ell$, the resulting bound is $s-1$ plus a sum over $1\le j<\ell$ of maxima of $s\binom{u+j}j-\binom{u+j}{j+1}$ for integral $u\ge0$. Each maximum is at most $[j(s+1/2)]^{j+1}/[j(j+1)!]$ by AM–GM on $u+1,\ldots,u+j,j((j+1)s-u)$ when the last term is positive. This avoids residue classes.
* `rank_bridge` uses $559/250<\sqrt5$ in (2), moving the worst lower-endpoint index for $\ell=3$ to $22$. The Laurent polynomials used for interval comparisons are convex directly in $r>0$ because their exponents are integers. `checked` uses kernel reduction on blocks of consecutive coefficients: on $[i,j]$ take the lower raising count $K_p(i)$ and the upper coefficient $j$ in the exclusion test. The Python verifier is not an input.
* `realizes_of_K` constructs colex segments by recursion on the largest available vertex and proves closure under deleting a vertex. Thus only the sufficient direction of Kruskal–Katona is needed, and it is proved directly.
