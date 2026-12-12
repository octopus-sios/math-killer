# Exact diagonal Ramsey numbers of induced diamonds

Let $Q_n$ be the subsets of an $n$-element set ordered by inclusion. An induced $D_j$ consists of a minimum, a maximum, and $j$ pairwise incomparable sets strictly between them. Write $R(D_j,D_j)$ for the least dimension forcing a monochromatic induced $D_j$ in every red/blue coloring.

**Theorem.** For every $j\ge 2$,

$$
R(D_j,D_j)=2\alpha(j),
\qquad
\alpha(j)=\min\left\{t:\binom{t}{\lfloor t/2\rfloor}\ge j\right\}.
$$

By Sperner's theorem, $\alpha(j)$ is the least dimension admitting an antichain of size $j$.

[Axenovich and Winter, Theorem 3](https://arxiv.org/pdf/2402.13423v1#page=3) ([journal version](https://doi.org/10.1016/j.disc.2025.114858)) proved the lower bound and the upper bound $\alpha(j)+\alpha(2j-1)$. Their §4.1 argument already gives equality for **odd** $t=\alpha(j)$: in dimension $2t$, the interval between their two chosen ranks has dimension $t+1$ and width $2\binom{t}{\lfloor t/2\rfloor}$. For **even** $t$ that interval has dimension only $t$, and its width is less than $2j-1$ since it is twice the width in dimension $t-1$. We recover room for the pigeonhole step by shifting both ranks outward.

The values for $j=2,3,4$ are known even in the multicolor setting; see [Bohman, Cong, Dubroff, Huang, Li and Ngo](https://arxiv.org/pdf/2610.20545v1#page=2). The value for $j=5$ also follows from the [separate multicolor bound for the five-diamond](../poset-ramsey-five-diamond/PROOF.md). The additional cases here are $j\ge6$ with even $\alpha(j)$, starting with $R(D_6,D_6)=8$. We consider only two colors.

## Lower bound

Put $t=\alpha(j)$. In any dimension $n<2t$, color ranks below $t$ red and all other ranks blue. Comparable sets of one color differ in size by less than $t$. The interval between them is therefore a Boolean lattice of dimension less than $t$, too narrow to contain the required antichain.

## Upper bound

Let $N=2t$, $a=\lfloor t/2\rfloor$ and $M=\binom{t}{a}$. Then $t\ge2$ and $M\ge j$. Assume there is a coloring of $Q_N$ with no monochromatic induced $D_j$. Call $\varnothing$ the bottom and $[N]$ the top. Their colors may coincide.

**Starting rank.** Some $a$-set $X_0$ differs in color from the bottom. Otherwise every set of size at least $t$ must have the other color: it has at least $M$ distinct $a$-subsets, which together with the bottom would give a diamond if it had the bottom color. But then the interval from any $t$-set to the top is monochromatic and its middle layer has size $M$.

### The rank shift for $t\ge3$

Set $b=t-a-1$. Thus $b=a$ for odd $t$ and $b=a-1$ for even $t$. In particular $1\le b\le a$. We need

$$
\binom{N-a}{b}\ge M.
$$

This is immediate for odd $t$. For even $t=2a$ we have $a\ge2$. Put $B=\binom{2a}{a-1}$ and $C=\binom{2a}{a-2}$. The consecutive ratios give

$$
M-B=\frac{B}{a},
\qquad
B=\frac{a+2}{a-1}C\le4C.
$$

Hence $M\le B+2C$. Applying Pascal's identity twice gives

$$
\binom{3a}{a-1}\ge\binom{2a+2}{a-1}\ge B+2C\ge M.
$$

**Go up.** There are $\binom{N-a}{b}\ge M$ sets of rank $N-b$ containing $X_0$, since we omit $b$ elements outside $X_0$. They cannot all have the top color: the top and whichever of $\varnothing,X_0$ has that color would complete a diamond. Choose one such set $Z$ differing in color from the top.

**Go down.** Inside $Z$ there are $\binom{N-b}{b}\ge\binom{N-a}{b}\ge M$ sets of rank $b$. They cannot all have the bottom color: the bottom and whichever of $Z,[N]$ has that color would complete a diamond. Choose one such set $X$ differing in color from the bottom. It need not lie inside $X_0$.

Now the interval $[X,Z]$ has dimension $N-2b=2a+2$. Its middle layer has size

$$
\binom{2a+2}{a+1}=2\binom{2a+1}{a}\ge 2M.
$$

At least $j$ of these sets have one color. Below them that color occurs among $\varnothing,X$, and above them it occurs among $Z,[N]$. The resulting diamond is induced because the middle sets have equal rank. This is a contradiction.

### The case $t=2$

Here $j=2$ and $N=4$. Consider the strict supersets of the singleton $X_0$ that have the top color. They form a chain: two incomparable ones would give a diamond with the top and the vertex of its color among $\varnothing,X_0$. The chain contains the top, so its least member contains some element $y$ outside $X_0$.

Let $Z=[4]\setminus\{y\}$. Neither $Z$ nor either of the two sets strictly between $X_0$ and $Z$ has the top color, since every member of the chain contains $y$. These three sets together with the vertex of their color among $\varnothing,X_0$ give a diamond, the final contradiction.

## Formal verification

[Lean 4 proof](../../lean/Conjectures/DiagonalDiamondRamsey.lean), namespace `DiagonalDiamondRamsey`. Theorem `sperner_number` identifies the two definitions of $\alpha$. Theorem `diagonal` proves the least-dimension property for every $j\ge2$, and `ramsey_eq` gives the displayed equality.
