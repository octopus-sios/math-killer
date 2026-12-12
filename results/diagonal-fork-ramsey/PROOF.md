# Two consecutive values for diagonal induced fork Ramsey numbers

Let $V_j$ consist of one minimum and $j$ incomparable leaves. Write $R_j=R(V_j,V_j)$ for the least dimension in which every red/blue coloring of the Boolean lattice has a monochromatic induced copy. For $j\ge2$ set

$$
M(t)=\binom{t}{\lfloor t/2\rfloor},\qquad
t=\min\{u:M(u)\ge j\},\qquad
k=\min\left\{r:\binom{t+r}{r}\ge j\right\},\qquad n=t+k.
$$

**Theorem.** For every $j\ge2$,

$$
R_j\in\{n,n+1\}.
$$

The value is $n$ on a set of natural density one. The value $n+1$ occurs on arbitrarily long intervals of consecutive $j$.

More quantitatively, define

$$
F_b(x)=(b+x)\log_2(b+x)-b\log_2 b-x\log_2 x,\quad
F_1(\rho)=1,\quad a=F_{1/2}(\rho).
$$

Here $\rho$ is the unique positive solution, $0<a<1$, and $F_b(0)=0$ by continuity. The number of indices $2\le j\le X$ with $R_j=n+1$ is at most $X^{(1+a)/2+o(1)}$. Along a sequence $X\to\infty$ the last $X^{a+o(1)}$ indices up to $X$ all have $R_j=n+1$. Thus an additive one above $n$ is needed despite the density-one result.

**Formal scope.** In [the Lean proof](../../lean/Conjectures/DiagonalForkRamsey.lean), `DiagonalForkRamsey.two_values` proves the two-point theorem for every $j\ge2$, with the Ramsey number specified as the least forcing dimension. `Threshold.star` identifies the maximum in the source, `incidence` proves (1), `exact_test` proves the sufficient test for the lower endpoint, and `exception_bound` proves the squared upper estimate in (2) with $j-1$ in place of $j$ on the right. The matching constructions, density-one asymptotics and transition estimates below are written proofs.

## Prior bounds and notation

[Axenovich and Winter, Theorem 4 and §4.2](https://arxiv.org/abs/2402.13423) give $N^{\ast}+1\le R_j\le N^{\ast}+3$, and point out that the upper bound drops to $N^{\ast}+2$ if $\alpha(2j-1)\le t+1$. Here $t=\alpha(j)$ and $n=N^{\ast}(j)+1$. Indeed $1\le k\le\lfloor t/2\rfloor$ by the choice of $t$. At $N=n-1$ all ranks up to $k-1$ have size below $j$ (binomial monotonicity up to the middle), while at any $N\ge n$ rank $k$ has size at least $j$. Thus $n-1$ is the largest $N\ge t$ for which $N-\beta(N,j)<t$, where $\beta$ is the first rank of size at least $j$.

Their proof in fact gives the upper bound at the first $N$ with $N-\beta(N,j)\ge\alpha(2j-1)$. We claim no improvement where that argument already suffices, including its exact values when the test succeeds at $N=n$ (for instance $j=7$ and $46\le j\le55$). Also $R_2=3$ follows from [Chen et al., Theorem 1.2](https://arxiv.org/abs/2108.08033) for their two-arm poset $V_{1,1}$. The improvement here removes the condition for the $n+1$ bound, gives a new test for the lower of the two values and exhibits intervals forcing the higher one.

For completeness the known lower bound $R_j\ge n$ follows by making ranks below $k$ red at dimension $n-1$, the rest blue. Red width is at most $\binom{n-1}{k-1}<j$ by the Lubell–Yamamoto–Meshalkin (LYM) inequality. Above a blue base the remaining dimension is at most $t-1$, too small by Sperner's theorem. Restriction gives countercolorings in every smaller dimension.

## Counting all possible bases together

Write $L=j-1$. Consider dimension $N=k+d$, $d\ge2$, and let

$$
s=k+\lfloor d/2\rfloor,\quad B=\binom Nk,\quad D=M(d),\quad C=\binom sk.
$$

Suppose $B>L$ and there is no monochromatic fork. Call the color of the empty set red. In each positive rank at most $L$ sets are red. In particular at least $B-L$ sets of rank $k$ are blue. For each such set, of its $D$ supersets of rank $s$ at most $L$ are blue. The other supersets are red. But there are at most $L$ red sets of rank $s$ in all, each containing at most $C$ blue sets of rank $k$. Consequently

$$
D\le 2L,\qquad (B-L)(D-L)\le LC. \tag{1}
$$

The first inequality uses one blue base as in the earlier argument. The second counts incidences with **all** the blue bases.

## The universal upper bound

Take $N=n+1$, so $d=t+1$. If $t$ is odd then $D=2M(t)>2L$. Otherwise write $t=2m$, so $1\le k\le m$.

First, if $m\ge2k$ then

$$
M(2m+1)\ge 2\binom{2m+k}{k}>2L.
$$

To see this, start at $m=2k$, $k=1$, where the weak inequality is equality. Along $m=2k$ the step from $k$ to $k+1$ multiplies $\binom{5k}{k}$ by at most $5(5/4)^4$: add four to the top argument one at a time (each factor at most $5/4$), then add one to both (factor $5$). In contrast $M(4k+1)$ grows by at least $(7/2)^2>5(5/4)^4$, since

$$
M(2m+3)/M(2m+1)=2(2m+3)/(m+2)\ge 7/2\quad(m\ge2).
$$

After reaching $m=2k$, increasing $m$ alone costs at most $(5/4)^2$ per step on the binomial side, proving the comparison.

It remains to consider $k\le m<2k$. For $k\ge4$ we have

$$
\begin{aligned}
B-L &> \binom{2m+k}{k-1}\\
&\ge (3/2)^{k-1}\binom{m+k}{k-1}\\
&= (3/2)^{k-1}\frac{k}{m+1} C
\ge \frac{27}{16} C.
\end{aligned}
$$

The first step uses Pascal's identity, the second the ratios $(2m+i)/(m+i)\ge3/2$ for $2\le i\le k$. Also $D/M(2m)=(2m+1)/(m+1)\ge5/3$, so $D-L>2L/3$. This contradicts (1).

For the remaining pairs, put $U=\min(M(2m),\binom{2m+k}{k})-1$. It suffices to contradict (1) at $L=U$, since both constraints only get easier as $L$ increases to $U$.

| $k$ | $m$ | $U$ | $B$ | $D$ | $C$ | contradiction |
|---:|---:|---:|---:|---:|---:|:---|
| 1 | 1 | 1 | 4 | 3 | 2 | $D>2U$ |
| 2 | 2 | 5 | 21 | 10 | 6 | $80>30$ |
| 2 | 3 | 19 | 36 | 35 | 10 | $272>190$ |
| 3 | 3 | 19 | 120 | 35 | 20 | $1616>380$ |
| 3 | 4 | 69 | 220 | 126 | 35 | $8607>2415$ |
| 3 | 5 | 251 | 364 | 462 | 56 | $23843>14056$ |

In the last five rows the comparison is $(B-U)(D-U)>UC$. This proves $R_j\le n+1$.

## A deterministic family at the binomial boundary

The following construction gives exact upper-end values without requiring $j$ close to $M(t)$. At $N=t+k$, set $B=\binom Nk$. We have

$$
B-k+1\le j\le B \quad\Longrightarrow\quad R_j=N+1.
$$

Put $b=B-j+1$, so $1\le b\le k$. Fix a $(k+1)$-set $W$. Color red:

* all sets of size below $k$;
* all $k$-sets except $b$ chosen $k$-subsets of $W$;
* all sets containing $W$.

Everything else is blue. A blue base of size $k$ is contained in $W$ and its blue supersets must avoid the one missing point of $W$. Thus it has at most $t-1$ free coordinates in blue. Larger bases also have at most $t-1$ free coordinates, so there is no blue fork.

We show the red width is at most $B-b=j-1$. Given a red antichain, we may raise its lowest rank to at least $k$ without decreasing its size. Indeed, replace the members of a lowest rank $i<k$ by their immediate red supersets. This preserves the antichain property; there are at least as many new members by counting inclusions, since each old member has at least $i+1$ immediate red supersets and each new member has at most $i+1$ predecessors. For $i=k-1$ at most two of $t+1$ immediate supersets are excluded, and $t-1\ge k$.

Let $\mathcal H$ be the members strictly above rank $k$ after these replacements, projected onto the complement of $W$, of size $u=t-1$. This projection is an antichain since every such member contains $W$. We claim that at least $|\mathcal H|$ red $k$-sets lie under the original (unprojected) members. This suffices, as none of those $k$-sets can also occur in the antichain.

For each $i=0,\ldots,k$ there are $w_i$ red $k$-sets with any prescribed outside part of size $i$, where $w_0=k+1-b\ge1$ and $w_i=\binom{k+1}{k-i}$ for $i>0$. Write $h_q$ for the number of $q$-sets in $\mathcal H$. A uniformly random maximal chain on the $u$ outside points meets a member of $\mathcal H$ at rank $q$ with probability $h_q/\binom uq$, and these events are disjoint. If $q\ge i$, the rank-$i$ element of that chain is contained in the member. Thus at least a fraction $\sum_{q\ge i} h_q/\binom uq$ of the outside $i$-sets lie under members of $\mathcal H$. The number of red $k$-sets in question is therefore at least

$$
\sum_{q=0}^{u}\frac{h_q}{\binom uq}
\sum_{i=0}^{\min(q,k)} w_i\binom ui \ \ge\ \sum_{q=0}^{u} h_q.
$$

For $q\le k$ retain just $i=q$ in the inner sum; for $q>k$ it totals $B-b=j-1\ge M(t-1)$. This proves the claim.

For instance $R_{44}=R_{45}=11$ ($t=8,k=2$). More generally, for **each** $k\ge1$ take the least $t\ge2k$ with $\binom{t+k}{k}\le M(t)$, which exists by exponential versus polynomial growth and satisfies $t>2k$. At $t-1$ we had $\binom{t+k-1}{k}>M(t-1)$, and $\binom{t+k-1}{k-1}\ge k$ (including $k=1$). Thus the entire $k$-term window above lies in $(M(t-1),M(t)]$ and has the stated $k$, since $\binom{t+k-1}{k}\ge k$ and hence even its smallest index exceeds $\binom{t+k-1}{k-1}$.

## Density one

Now use (1) at $N=n$, so $d=t$ and $D=M(t)$. A sufficient test for $R_j=n$ is

$$
(B-j+1)(D-j+1)>(j-1)C.
$$

For example, $11\le j\le13$ gives $t=6$, $k=2$, $B=28$, $D=20$, $C=10$. Even at $j=13$ we have $16\cdot8>12\cdot10$, so $R_{11}=R_{12}=R_{13}=8$. In contrast, the single-base test at dimension eight has $\beta(8,j)=2$ and $M(6)<2j-1$.

At every exception to $R_j=n$ we must have

$$
1\le\min(B,D)-j+1\le \sqrt{jC}. \tag{2}
$$

We give details of the growth rates. Stirling's formula gives $\log_2 M(t)=t+O(\log t)$ and hence $\log_2 j=t+O(\log t)$ by minimality of $t$. Also $k/t\to\rho$: along any converging subsequence of these ratios, with limit $x\in[0,1/2]$, both $\binom{t+k}{k}$ and $\binom{t+k-1}{k-1}$ have base-two logarithm divided by $t$ tending to $F_1(x)$, and they bracket $j$. Here the entropy estimate follows directly by applying $\log_2 u!=u\log_2 u-u\log_2 e+O(\log(u+2))$ to the three factorials, including at the endpoints. Since $F_1$ is strictly increasing with $F_1(0)=0$ and $F_1(1/2)>1$, the limit is unique. The same calculation gives $C=2^{at+o(t)}$, where $0<a<1$ by strict increase of $F_b(\rho)$ in $b$.

For $j\le X$ there are only $O((\log X)^2)$ possible pairs $(t,k)$. At fixed $(t,k)$ the values $B,D,C$ are fixed. By (2) there are at most $X^{(1+a)/2+o(1)}$ exceptional $j$ for that pair, since $C\le X^{a+o(1)}$ uniformly. The polylogarithmic factor is absorbed by the $o(1)$ in the exponent.

## The scale of the transition near a central binomial coefficient

For every sufficiently large $k$ choose the **least even** $t=2m\ge2k$ such that

$$
B=\binom{t+k}{k}\le (5/2)M(t).
$$

Write $X=M(t)$, $N=t+k$, $s=k+m$, $J=\binom Ns$, $C=\binom sk$. In the whole range $19X/20\le j\le X$ the parameters of $j$ are $t,k$, and

$$
\begin{aligned}
j\le X-32C &\implies R_j=N,\\
j\ge X-C/2000 &\implies R_j=N+1.
\end{aligned}
$$

Thus on these blocks the number of final indices requiring the extra dimension has order $C=X^{a+o(1)}$: the switch is located up to a constant factor in the distance from $X$. There is just one switch, by monotonicity in $j$.

### Size estimates

The choice of $t$ exists by exponential versus polynomial growth for fixed $k$. For large $k$ it exceeds $2k$, since $\binom{3k}k/\binom{2k}k\ge (3/2)^k$. By minimality,

$$
\frac BX > \frac52\cdot\frac{M(t-2)}{M(t)}\frac{(t+k)(t+k-1)}{t(t-1)}.
$$

This ratio is bounded away from zero, so the same Stirling calculation as above gives $k/t\to\rho$. Since $2/7<\rho<3/10$ by substitution, the right side tends to $5(1+\rho)^2/8>33/32$. Consequently for all sufficiently large $k$,

$$
33X/32<B\le5X/2,\qquad
\binom N{k-1}=\frac{k}{t+1}B<3X/4.
$$

In particular the claimed parameters follow, because $M(t-1)=X/2$ and $\binom{N-1}{k-1}<3X/4$. Wherever $R_j=N+1$ we have $(X/32)(X-j+1)<XC$ by (1), proving the first implication. We prove the second by constructing one coloring which works throughout the stated top window.

### A sparse covering without adjacent sets

We want at most $X/25$ sets of rank $s$ such that every $k$-set is contained in at least $C/1200$ of them, and no two chosen sets differ by a single exchange. To obtain these conditions together, use the graph on rank $s$ joining pairs that differ by a single exchange. It has degree $\Delta=s(N-s)$. Take each vertex independently with probability $p=X/(50J)$ and retain it only if selected with no selected neighbor. Here $BX=JC$ by counting inclusions, whence

$$
p=\frac{C}{50B},\qquad \Delta p=o(1)
$$

by $a<1$. The probability of retention is $p(1-p)^\Delta\ge p/2$. For any fixed $k$-set, the number of retained vertices above it has mean $\mu\ge Xp/2\ge C/300$.

For concentration, greedily color the square of the graph with at most $r=1+\Delta^2$ colors; this is possible by its maximum degree. Within each class the closed neighborhoods are disjoint, so retention indicators are independent. For the fixed $k$-set, discard classes contributing less than $\mu/(2r)$ in expectation. The remaining classes contribute at least $\mu/2$ in expectation. In any such class, the probability of getting less than half its mean is at most $\exp(-\mu/(16r))$ by the Chernoff bound. Indeed for an independent Bernoulli sum $Y$ of mean $v$, $\mathbb E[2^{-Y}]\le \exp(-v/2)$ by multiplying the expectations, so $\Pr(Y<v/2)\le 2^{v/2}\exp(-v/2)\le\exp(-v/8)$. The union bound over all $B$ bases and classes gives failure probability at most $Br\exp(-C/(4800r))=o(1)$, since $C$ grows exponentially while $r$ is polynomial in $t$. Outside this failure event every $k$-set lies in at least $\mu/4\ge C/1200$ retained sets. The expected number initially selected is $X/50$, so with probability at least $1/2$ it is at most $X/25$. This proves existence of the desired family.

### Why each deleted central set costs a full unit of width

In a Boolean lattice of dimension $2m$, remove some middle sets, no two differing by a single exchange. The remaining width equals the number of remaining middle sets. To see this, raise each lowest rank of any antichain below the middle to its immediate remaining supersets. This does not shrink the antichain: before rank $m-1$ use ordinary degree counting, and at that rank each member still has at least $m$ supersets of size $m$ since at most one was removed, while each new member has at most $m$ predecessors. Then lower ranks above the middle by the dual argument. Each replacement preserves incomparability with untouched members, as any offending containment would already have involved an old member.

Color all ranks below $k$ and the retained family red, everything else blue. The red width is at most $\binom N{k-1}+X/25<19X/20$ by LYM on the low ranks. A blue base of size greater than $k$ leaves too little dimension. Above each blue $k$-set we have a lattice of dimension $2m$ with at least $C/1200$ central sets removed from blue, still with no single-exchange pair among the removed sets. Thus the blue width there is at most $X-C/1200<j$ when $j\ge X-C/2000$. This proves the claimed lower construction and the long-interval assertion.

The intervals $X-C/2000\le j\le X$ also witness a strict improvement over the single-base upper bound in §4.2 of Axenovich–Winter. Indeed $M(t+1)=(2-1/(m+1))X<2j-1$ throughout for large $t$ since $C=o(X/(m+1))$, and

$$
\binom{N+1}{k-1}=\frac{N+1}{t+2}\binom N{k-1}<j
$$

because the factor tends to $1+\rho<4/3$ and $\binom N{k-1}<3X/4$. Thus $\beta(N+1,j)\ge k$ and $N+1-\beta(N+1,j)\le t+1<\alpha(2j-1)$. Their test cannot succeed earlier either, by monotonicity of the binomials in the ground-set size.
