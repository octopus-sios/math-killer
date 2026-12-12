# Daykin's three-wise union problem: a near-cover on influential coordinates

**Partial result.** Let $X$ have $n\ge 4$ points. Suppose $\mathcal F\subseteq 2^X$ covers $X$, but no three members, not necessarily distinct, cover $X$. Write

$$
t_2=\min_{A,B\in\mathcal F}|X\setminus(A\cup B)|.
$$

If $t_2\ge 26$, some point belongs to at most $2^{n-4}$ members. In fact, a counterexample has two kinds of near-cover by a pair: one missing at most 43 influential points and no others, and one missing at most 24 influential points and at most one other. The pairs need not be the same.

The source is [Frankl and Wang, *The Minimum Degree of Four-wise Union Families*, Conjecture 1.4 and §4](https://arxiv.org/abs/2612.09658). They prove the case $r=4$ and report that $r=3$ remains open. Their §4 bound in the three-wise case is $(63/736)2^n$. We use their singleton and cubic Fourier observations, but split the spectrum using a trace constraint instead of bounding all coefficients by the same number.

## Localisation theorem

Write $\mathcal D$ for the downset of all subsets of members of $\mathcal F$. Passing to $\mathcal D$ preserves both non-covering by three and $t_2$, and cannot decrease any degree. Set $N=2^n$, $a=|\mathcal D|/N$, and $d_i=|\{A\in\mathcal D:i\in A\}|/N$. Let

$$
R=\frac{69/100+3a}{43},\qquad H=\{i\in X:a-2d_i\ge R\}.
$$

Write $P(L)=2^{|L|}|\{A\setminus L:A\in\mathcal D\}|/N$ for the density of the outside trace. Suppose all $d_i>1/16$, as must hold in a counterexample. Then:

1. There exists $K\subseteq H$ of size at most 43 with $P(K)>1/2$.
2. There exists $K\subseteq H$ of size at most 24 with $P(K)>1/2$ or $P(K\cup\{i\})>1/2$ for some point $i$. Here one can even require $a-2d_j\ge109/4000$ for every $j\in K$.

Whenever $P(L)>1/2$, two members of the trace are complementary, so two members of $\mathcal D$, and hence two of $\mathcal F$, cover $X\setminus L$. This proves both assertions about near-covers and, by the second one, the claimed Daykin bound when $t_2\ge26$.

### Fourier identities and a local energy bound

Write $\chi_S(A)=(-1)^{|S\cap A|}$ and $c_S=N^{-1}\sum_{A\in\mathcal D}\chi_S(A)$. Then $c_\varnothing=a$ and $c_{\{i\}}=a-2d_i$. For $i\in S$, pairing every member containing $i$ with its deletion cancels both signs, so

$$
|c_S|\le c_{\{i\}}\le M,\qquad M=a-1/8.
$$

Expanding the cube gives $\sum_{S\subseteq X}(-1)^{|S|}c_S^3=0$: for each ordered triple of members there is a point missed by all three, and toggling that point in $S$ reverses the summand. In particular

$$
a^3\le\sum_{S\ne\varnothing}|c_S|c_S^2 .
$$

For $L\subseteq X$ let $m_T$ count members of $\mathcal D$ with intersection $T$ on $L$. Expanding the squares gives

$$
\sum_{S\subseteq L}c_S^2=\frac{2^{|L|}}{N^2}\sum_{T\subseteq L}m_T^2.
$$

In fact only pairs agreeing on $L$ contribute, by toggling any coordinate of disagreement. For $L=X$ this sum is $a$. If the outside trace on $X\setminus L$ has density at most $1/2$, every $m_T$ is at most $N/2^{|L|+1}$, so the sum is at most $a/2$.

### Why the trace outside all heavy coordinates is large

The full energy bound gives $a^3\le M(a-a^2)$, hence $2a^2-9a/8+1/8\le0$ as $a>0$. Thus

$$
M\ge Q(a):=4a^2-5a/4+1/8>R,
$$

where the strict inequality follows from

$$
43(Q(a)-R)=172(a-227/1376)^2+1087/275200.
$$

For $S$ not contained in $H$, one has $|c_S|\le R$. Were the outside trace for $H$ of density at most one half, the local energy estimate would give

$$
a^3
\le R a + (M-R)\sum_{S\subseteq H} c_S^2-Ma^2
\le R a/2 + M(a/2-a^2).
$$

Rearranging gives $R\ge Q(a)$, a contradiction.

In fact the whole argument works unchanged with the threshold

$$
R'=\max(R,109/4000)
$$

in place of $R$, since $Q(a)=4(a-5/32)^2+7/256>109/4000$. Thus for either threshold we can use the full set of points meeting it if that set is small enough.

### Why 43 heavy coordinates suffice

Suppose $K\subseteq H$, $|K|=43$, has outside trace density at most one half. Grouping by intersections with $K$ gives

$$
\begin{aligned}
69/100
&=43R-3a \le \sum_{i\in K}c_{\{i\}}-3a \\
&=\frac1N\sum_{T\subseteq K}(40-2|T|)m_T \\
&\le \frac{1}{2^{44}}\sum_{j=0}^{19}(40-2j)\binom{43}{j}
=\frac{12055048031328}{17592186044416}<69/100.
\end{aligned}
$$

The upper bound drops nonpositive terms and uses the same fibre cap as the energy estimate. The integer numerator follows by starting with $\binom{43}{0}=1$ and multiplying by $(43-j)/(j+1)$ for successive terms. This contradiction proves the first assertion.

### A cross-inequality for sections

For the second assertion, suppose $K\subseteq X$ satisfies $P(K)\le1/2$ and $P(K\cup\{i\})\le1/2$ for all $i$. Write $Y=X\setminus K$ and let

$$
\mathcal D_T=\{B\subseteq Y:B\cup T\in\mathcal D\},\qquad b_T=|\mathcal D_T|/2^{|Y|}\quad(T\subseteq K).
$$

We claim that whenever $T,U,W\subseteq K$ cover $K$,

$$
b_T+b_U+b_W\le 1.
$$

Each $b_T$ is at most $1/2$. Every nonconstant Walsh coefficient of the section $\mathcal D_T$, normalised on $Y$, is bounded in absolute value by $1/2-b_T$. Indeed, it suffices by the deletion argument to prove this for a singleton $\{i\}\subseteq Y$. Its coefficient plus $b_T$ equals the density of the section with $i$ fixed absent, which is at most $P(K\cup\{i\})$.

Reorder the three sections so that $x=b_T$ is largest, and put $y=b_U$, $z=b_W$. No choice of a member from each section covers $Y$, so the signed sum of the **products** of the three corresponding Walsh coefficients vanishes, by exactly the same expansion as for the cube. Isolate the constant term, apply the coefficient bound to the first factor and $2|uv|\le u^2+v^2$ to the product of the other two. Total squared mass minus the constant term is $y-y^2$ and $z-z^2$ respectively. Hence

$$
2xyz\le(1/2-x)(y(1-y)+z(1-z)).
$$

If $x+y+z>1$, both $y,z>1-2x\ge0$. This gives $(1/2-x)(1-y)<zx$ and $(1/2-x)(1-z)<yx$, contradicting the last display. This proves the claim.

### Why 24 heavy coordinates and one further point suffice

Let $K$ be any 24 points meeting the threshold $R'$ and suppose the preceding trace bounds hold. Let $\gamma_j$ be the average of $b_T$ over all $j$-subsets of $K$. These averages are nonincreasing by downward closure (use initial segments of a uniform permutation). Applying the cross-inequality to random partitions into blocks of sizes $(8,8,8)$ and $(6,9,9)$ gives

$$
3\gamma_8\le1,\qquad \gamma_6+2\gamma_9\le1.
$$

Now let $w_j=(24-2j)\binom{24}{j}$ for $0\le j\le11$. As before, group by intersections and discard nonpositive terms:

$$
2^{24}\sum_{i\in K}c_{\{i\}}\le\sum_{j=0}^{11} w_j\gamma_j.
$$

The four weight totals for $j=0,\ldots,5$; $6,7$; $8$; and $9,10,11$ are respectively $807576$, $5076192$, $5883768$ and $20682336$. The first group has average at most $1/2$. For the other three groups together the weighted average is at most $1/3$: use $\gamma_6$, $1/3$, $\gamma_9$ as upper bounds and pair each unit of weight in the second group with two units in the last, where even the unused weight has average at most $1/3$. Thus

$$
2^{24}\sum_{i\in K}c_{\{i\}}
\le\frac{807576}2+\frac{32449872-807576}3
=10951220<2^{24}\cdot24\cdot\frac{109}{4000}.
$$

This contradicts the choice of $K$. Together with the full-set argument for $R'$ if fewer than 24 points meet the threshold, this proves the second assertion.

## Scope and comparison

The condition $t_2\ge26$ does not itself force small density. For arbitrarily large odd $m$, take $m$ points and one extra point. Allow all sets avoiding the extra point of size at most $(m-25)/2$ and all sets containing it of total size at most 25. For $m\ge75$ the family contains every 25-set. No three cover: one would have to contain the extra point, leaving at most $24+2\cdot(m-25)/2=m-1$ ordinary points covered. A pair covers at most $m-25$ points, attained by two disjoint sets of maximum size avoiding the extra point. Thus $t_2=26$. The density tends to $1/4$ by binomial symmetry and the vanishing central binomial probability. Thus even a density bound followed by the single maximum-coefficient estimate from §4 of Frankl–Wang would not give the result in this range.

For additional context, a separate general bound follows by combining the singleton observation with [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503). Join two subsets of $X$ if their symmetric difference belongs to $\{X\setminus A:A\in\mathcal D\}$. This simple regular graph is triangle-free: three such differences would sum to zero modulo two, forcing the original three members to cover. Its signless Laplacian has eigenvalues $N(a+(-1)^{|S|}c_S)$ on the Walsh basis, so its least eigenvalue is $2N\min_i d_i$. Their bound $7N/50$ therefore yields $\min_i d_i\le7/100$. This comparison does not enter the proof.

At the other end, $t_2=2$ follows directly by adapting the cross-trace argument of Frankl–Wang §2. Partition all but the two missed points $i,j$ into two members of $\mathcal D$. No member contains both $i,j$. On each block the traces of the two links cannot contain complementary sets across the links, since adding the other block would cover. Thus their sizes sum to at most the block's power-set size and their product is at most a quarter of its square. Multiplying over the two blocks bounds the product of the link sizes by $2^{2(n-4)}$. Covering excludes $t_2<2$. The range $3\le t_2\le25$ is not settled by these arguments.
