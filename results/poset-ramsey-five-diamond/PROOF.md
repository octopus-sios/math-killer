# Charging the missing middle of a five-diamond

For the induced poset Ramsey number of the diamond with five incomparable middle elements, we prove

$$
4k \le R_k(D_5) \le \left\lfloor \frac{53k}{12}\right\rfloor
\qquad (k\ge 1).
$$

In particular $R_2(D_5)=8$, closing the $8 \le R(D_5,D_5) \le 9$ gap from [Axenovich and Winter, Theorem 3 (*Discrete Mathematics* 349 (2026), 114858)](https://doi.org/10.1016/j.disc.2025.114858). The upper bound improves $5k$ in [Bohman, Cong, Dubroff, Huang, Li and Ngo, arXiv:2610.20545v1](https://arxiv.org/abs/2610.20545v1), immediately after the corollary on $D_3,D_4$. This does not determine the answer for general $k$.

Recall the lower bound: color the $4k$ levels of $B_{4k-1}$ in consecutive blocks of four. Comparable sets of one color bound an interval of dimension at most three, which has width at most three by Sperner's theorem.

## Why colors should be counted together

Consider a $k$-coloring of $B_n$ with no monochromatic induced $D_5$. Choose a uniformly random maximal chain $X_0,\dots,X_n$. For a fixed color red, condition on the *sets* giving its first and last occurrences, say $A=X_l$ and $B=X_{l+d}$. This min-max partition follows the full-chain method of [Griggs, Li and Lu](https://arxiv.org/abs/1010.5311). The order in which the $d$ elements of $B\setminus A$ enter is uniform: permuting them preserves the endpoints and all sets outside the interval. Each interior level of the interval contains at most four red sets, since five would form the required antichain.

For $d=4$ the expected number of red hits can therefore be as high as $2+1+4/6+1=14/3$. But the missing middle sets are hits of **other** colors, surrounded by red on both sides in the densest case. This makes those hits costly for their own colors.

## Scoring a chain

Give each hit 12 points for its color. At each index $2\le i\le n-2$ perform this transfer:

* If the two ends of $[X_{i-2},X_{i+2}]$ and **every** set at relative ranks 1 and 3 of this interval have a common color different from that of $X_i$, transfer 9 points from the common color to the color of $X_i$.

The total score stays $12(n+1)$. We show that each color has expected score at most 53. If it is absent or hits only once, its score is at most 21. Condition as above with $d\ge 1$.

A red hit receiving a transfer has no other red hit within two steps on either side. **Moreover, both ways to take the next two steps have a nonred first step**, and likewise going backwards. The latter observation is needed even though only one of these orders occurs on the chain.

For $d=1,2$ there is no receipt and at most 36 points. For $d\ge 3$ let $a,b$ count red sets in the interval at relative ranks $1,d-1$ respectively. Each is at most $\min(4,d)$. Count the two endpoint hits as 24 points. Pair the possible receipt at the first endpoint with the hits at rank 1: the combined expected contribution is at most

$$
g_d(a)=\frac{12a}{d}+9\frac{\binom{d-a}{2}}{\binom d2}.
$$

Indeed both of the next two elements must avoid the $a$ red choices for a receipt. The analogous bound at the last endpoint is $g_d(b)$. No hit at ranks $1,2,d-2,d-1$ can receive. Since $g_d$ is convex, its maximum on an interval is at an endpoint.

* For $d=3$, $g_3\le 12$, so the score is at most 48.
* For $d=4$, $g_4(4)=12$ and $g_4\le 9$ on $[0,3]$. If $a,b$ are not both 4, we get at most $24+12+9+12\cdot4/6=53$. Otherwise each nonred middle hit costs red a transfer, giving at most $24+24+12\cdot4/6-9\cdot2/6=53$.
* For $d=5$, $g_5\le 48/5$ on $[0,4]$, and the two middle ranks contribute at most $2\cdot12\cdot4/10$, for a total of $264/5<53$.
* For $d\ge 6$, $g_d\le 9$ on $[0,4]$ since $g_d(4)-9=(132-24d)/(d(d-1))$. Counting up to 21 points for each hit at ranks $3$ through $d-3$, we get at most

$$
42+\frac{96}{\binom d2}+\frac{84(d-5)}{\binom d3}.
$$

Here $\binom di\ge\binom d3$ throughout the indicated range. The last two terms sum to $53/5$ at $d=6$. For $d\ge7$ they are at most $96/21$ and $168/35$, respectively: $(d-5)/\binom d3$ is nonincreasing from 7 onwards by comparing successive terms. In either case the score is below 53.

This proves $12(n+1)\le 53k$. Taking $n=\lfloor53k/12\rfloor$ contradicts this inequality, as claimed.

## Formal verification

[The Lean proof](../../lean/Conjectures/PosetRamseyFiveDiamond.lean) establishes the new upper bound. In namespace `PosetRamseyFiveDiamond`, `avoidance` gives the score inequality and `ramsey` forces the induced diamond. The known lower bound above is not needed in Lean.
