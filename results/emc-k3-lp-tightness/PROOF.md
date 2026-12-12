# The pair-inequality LP is not tight

**No** to Daniel-Antoniu Bence-Muk's [Question 6.2, p. 7](https://arxiv.org/pdf/2612.17085v1#page=7).
At $r=58$ and $n=3r+1=175$ there is a feasible point of (S)–(P) with

$$
2\left(\sum_e x_e-U(175,58)\right)
=45038874556070606504774275493918125961158334>0.
$$

Here $U(n,r)=\binom nr-\binom{n-2}r$ counts the sets meeting $\{0,1\}$.
The point uses weights $0,1/2,1$. This refutes **LP tightness**, not the Erdős Matching Conjecture. We do not claim that 58 is the first failure or that this point is optimal.

## The prefix construction

Use the [source conventions](SOURCE.tex): $[k]=\{0,\ldots,k-1\}$, and $u\succcurlyeq v$ means componentwise domination of increasing tuples. For an $r$-set $e$ put $h_e(k)=|e\cap[k]|$.

Start every edge at weight $1/2$. Only edges containing 0 may rise to 1, so a disjoint triple automatically has weight at most 2. To satisfy the pair inequalities we must also give weight 0 to certain edges. The key is that if $e$ dominates two disjoint edges avoiding $c$, then

$$
2h_e(k)+h_c(k)\le k
$$

for **every** prefix. Thus a single barrier for $e$ determines a complementary test for $c$.

In detail, for $1\le k\le n$ take integers $b_k>k/3$ with $b_1=1$. Define two classes by

$$
\begin{aligned}
L &= \{e : h_e(k)<b_k \text{ for every }k\},\\
H &= \{e : 0\in e,\ h_e(k)+2b_k>k \text{ for every }k\}.
\end{aligned}
$$

The first prefix separates them: no member of $L$ contains 0. Put

$$
x_e=\frac{1-\mathbf{1}_{e\in L}+\mathbf{1}_{e\in H}}2.
$$

This lies in $[0,1]$. Check all rows directly:

- **(S)** If $u\succcurlyeq v$ then $h_u(k)\le h_v(k)$: every coordinate of $u$ below $k$ has its counterpart in $v$ below $k$. Thus $v\in L$ implies $u\in L$, and $u\in H$ implies $v\in H$. Hence $x_u\le x_v$.
- **(T)** For $\tau=(2,5,\ldots,3r-1)$ we have $h_\tau(k)=\lfloor k/3\rfloor$ when $n=3r+1$. If $e\succcurlyeq\tau$, then $h_e(k)\le h_\tau(k)<b_k$ at every prefix, so $x_e=0$.
- **(M)** Among three pairwise disjoint sets at most one belongs to $H$. Their sum is at most $1+1/2+1/2=2$. This works for every triple, in particular the partitions of $[3r]$.
- **(P)** Suppose $a,b,c$ are pairwise disjoint and $e\succcurlyeq a,b$. Then $2h_e(k)+h_c(k)\le h_a(k)+h_b(k)+h_c(k)\le k$, as asserted above. At $k=1$ this forces $0\notin e$, so $x_e\le 1/2$. If $c\notin H$ we are done. Otherwise $2h_e(k)\le k-h_c(k)<2b_k$ for every $k$, so $e\in L$ and $x_e+x_c=1$. No restriction to canonical pairs is needed.

## An exact count at 58

For $n=175$ use

$$
b_k=\min\left\{
\left\lfloor\frac{k+1}{2}\right\rfloor,
\left\lfloor\frac{k+11}{3}\right\rfloor,
\left\lfloor\frac{175+k+8}{6}\right\rfloor
\right\}.
$$

The first term is $\lceil k/2\rceil$, the second exceeds $k/3$, and the third is at least $\lfloor(2k+8)/6\rfloor>k/3$. Also $b_1=1$.

For either class, let $D(k,j)$ count $j$-subsets of $[k]$ passing the tests up to $k$. Set $D(0,0)=1$ and use zero for out-of-range indices. For $k>0$,

$$
D(k,j)=\mathbf{1}_{F(k,j)}\big(D(k-1,j)+D(k-1,j-1)\big),
$$

by omitting or taking $k-1$. The last test $F(k,j)$ is $j<b_k$ for $L$; for $H$ it is $j+2b_k>k$ and, if $k=1$, also $j>0$. This gives the following integer values:

```
|L| = 20214888838118865955412356212076483574678428480
|H| = 33342715132119616861459651400211164246420767494
C(175,58) = 120499357810674686969470587353270181342721401000
C(173,58) = 53708285195615003334964033220314709398470110160
```

Substitution in $2\sum_e x_e=\binom{175}{58}-|L|+|H|$ gives the strict excess stated above.

**Verification.** [Lean 4](../../lean/Conjectures/EmcK3LpTightness.lean) proves feasibility using the sorted coordinates, proves the recurrence by splitting finite sets, evaluates both counts and binomial coefficients in the kernel, and proves `EmcK3LpTightness.counterexample`. The independent [Python checker](verify.py) tracks both tests jointly and rejects mutated barriers.

```sh
python3 results/emc-k3-lp-tightness/verify.py
cd lean
lake build Conjectures.EmcK3LpTightness
lake env leanchecker Conjectures.EmcK3LpTightness
```

## Why the barrier works at large scales

This further observation is analytic, separate from the Lean proof of the counterexample. In fact the LP optimum divided by $\binom{3r+1}r$ tends to $2/3$, while the two-star density tends to $5/9$.

For the upper bound, average (M) over a uniformly random ordered triple of disjoint edges. Each marginal is uniform, so the mean weight is at most $2/3$. For the reverse bound the aim is to make $L$ negligible and $H$ nearly the whole star at 0. The coefficient 2 in the prefix bound for (P) means that testing an upward fluctuation of size $t$ costs only a downward tail beyond $2t$.

Fix $t>0$, a positive integer $m$ and an integer $K\ge 2$. For sufficiently large $r$ use the same construction at lengths $k=K,K^2,\ldots,K^m$, with

$$
b_k=\left\lceil k/3+t\sigma\sqrt{k}\right\rceil,\qquad \sigma=\sqrt{2}/3.
$$

Take $b_1=1$ and $b_k=k+1$ at every other length. At the selected lengths write $Z_k=(h_e(k)-k/3)/(\sigma\sqrt{k})$. Membership in $L$ requires all $Z_k<t$. A set containing 0 can fail to be in $H$ only if some $Z_k\le -2t$.

For a uniform edge, first let $r\to\infty$ with the lengths fixed. Its first $s=K^m$ membership bits converge in law to independent bits with success probability $1/3$: the probability of any given pattern with $j$ ones is $\binom{n-s}{r-j}/\binom nr\to (1/3)^j(2/3)^{s-j}$. Now let $K\to\infty$ with $m$ fixed. Under this independent law the selected $Z_k$ converge jointly to independent standard normals. Indeed the increments on successive disjoint blocks, each centered and divided by its own standard deviation, do so by independence and the central limit theorem. At each length after the first the preceding prefix contributes variance $1/K$ to $Z_k$, and the new block has scaling factor $\sqrt{1-1/K}$.

Write $p=\Pr(G\ge t)$ and $q=\Pr(G\ge 2t)$ for a standard normal $G$. By continuity at these thresholds and a union bound, the liminf of the normalized optimum is at least

$$
\frac12\left(1-(1-p)^m+\frac13-mq\right).
$$

Indeed this bounds the optimum from below by taking the above limits in the mean weight of the constructed point; $\Pr(0\in e)\to1/3$. Set $m=\lceil t/p\rceil$. Then $(1-p)^m\le e^{-t}$, and $mq\le(t+1)e^{-3t^2/2}$ by integrating the normal density inequality $\varphi(x+t)\le e^{-3t^2/2}\varphi(x)$ for $x\ge t$. Letting $t\to\infty$ proves the limit.
