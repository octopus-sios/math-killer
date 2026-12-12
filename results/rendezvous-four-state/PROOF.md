# Singleton inputs and the four-state rendezvous time

Let $T_k$ be the length of a shortest word merging **some** $k$ distinct states of a synchronizing complete deterministic automaton. Neither the starting set nor its destination is prescribed.

**Theorem.** Uniformly over all finite alphabets, for all sufficiently large $n$,

$$
T_4 \le \frac{17}{60}n^2.
$$

Moreover for a **strongly connected** automaton on $n\ge4$ states and every integer $K\ge1$,

$$
4T_4\le n^2+2n\lfloor n/K\rfloor+8(n+1)+8\cdot 3^K(T_3+n). \tag{1}
$$

In particular, along strongly connected sequences with $T_3=o(n^2)$, one has $T_4\le(1/4+o(1))n^2$: divide by $n^2$, let $n$ tend to infinity for fixed $K$, then let $K$ grow.

The first result improves the leading coefficient $81/242$ in [Su, Theorem 1](https://arxiv.org/abs/2612.02493v1), not the lower-order terms or the range of validity. It does **not** resolve the proposed $2n+1$ bound. [Zhang, v2, Supplement S1, Larger subsets](https://arxiv.org/abs/2609.19173v2) asks whether the maximum is $(k-2)n+1$ for strongly connected **binary** automata; our upper bound for $k=4$ does not require either restriction.

The proof builds on the heavy fibres and pair graphs of [Behague and Johnson](https://arxiv.org/abs/2008.12166v2) and the pre-triple cut of Su. The new ingredient for long triple times is a collection of singleton **inputs** of nearly minimum-rank words. Closing this collection approximately under unique preimages limits the number of short-distance pairs and makes some of the holes needed to prevent a four-state merge cost two states instead of one.

## Pair bookkeeping

Words act on the right on $Q$, where $|Q|=n$. Write $T=T_3$, $D=T_4$. The distance of a pair of distinct states is the length of a shortest word merging it, finite by synchronization. Write $G_s$ for the graph of pairs of distance at most $s$, and $g_s(S)$ for **twice** the number of edges induced on $S$. On a shortest path from a pair to a singleton, the successive pairs have distances decreasing by exactly one. Thus $g_s(Q)\ge 2s$ for every nonnegative integer $s$ up to the maximum pair distance.

Here is the Frankl–Pin argument with a subtraction. Let $A$ have size $l\ge2$ and let $d$ be the minimum length of a word strictly compressing $A$. For any $0\le s\le d$ and any $S\subseteq Q$ of size $r\ge l$,

$$
2s+(r-l)^2\le (n-l+2)^2+g_s(S). \tag{2}
$$

Follow a pair of $A$ that merges at the last step. List the last $s$ nonsingleton pairs in reverse order, with distances $1,\ldots,s$. Each lies in the corresponding $l$-element image of $A$, which contains no earlier listed pair, by minimality. Delete the listed pairs inside $S$. Fix $l-2$ points of $S$ and append all pairs on the remaining points of $S$, using each pair together with the fixed points as its witness. No retained pair is contained in $S$. We have deleted at most $g_s(S)$ ordered pairs and appended $(r-l+2)(r-l+1)$, counting both orientations.

For completeness, double each list entry by taking the two orientations at the same level. Label states by distinct rational numbers. The rows

$$
(x^i y^j)_{0\le i,j\le n-l+1}
$$

of the ordered pairs $(x,y)$ are independent. Indeed for a pair $(a,b)$ with witness $W$ the polynomial

$$
(X-b)\prod_{t\notin W}(X-t)(Y-t)
$$

has the allowed degrees, vanishes on all earlier pairs and on $(b,a)$, and is nonzero at $(a,b)$. This rules out a relation by considering a last nonzero coefficient. Hence the number of ordered pairs is at most $(n-l+2)^2$, proving (2). Without deletion and appending we get $2d\le(n-l+2)^2$. We use this slightly relaxed form of the classical compression bound throughout.

The defect of $w$ is $n-|Qw|$. Its heavy image states are those with at least two preimages. If $|w|<D$, all fibres have size at most three, so the number of heavy states is at least half the defect. If $|w|<T$, it equals the defect. Compressing the heavy states merges at least four of the original states.

## A short rank plateau

First assume strong connectivity and $n\ge4$. Each transfer from one state to another costs at most $n-1$ letters by deleting loops. A singular letter exists by synchronization, so each state can receive a double within $n$ steps. Similarly each state can receive a triple in fewer than $T+n$ steps. If $w$ gives $v$ a fibre of size at least $k$ and $|w|+s<T_{k+1}$, every neighbor of $v$ in $G_s$ is absent from $Qw$. In the uses below $|w|<D$, so another point of the image exists, giving a pair of distance greater than $s$.

Let $b(m)$ denote the **unnormalized** maximum defect at length at most $m$. For positive integers $L,J,b_0$, there is an $m$ such that

$$
b_0\le m\le L^J b_0,\qquad b(Lm)\le b(m)+\lfloor n/J\rfloor.
$$

Otherwise each of the $J$ intervals with successive endpoints $b_0,Lb_0,\ldots,L^J b_0$ would increase the defect by more than $n/J$.

For (1), use $L=3$, $J=K$, $b_0=T+n$. Take a word $u$ attaining $a=b(m)$, and put $S=Qu$. Assume $D>2m$, as otherwise (1) is immediate. Every $v\in S$ can receive a triple under a word ending in $u$ of length strictly less than $2m$: send a merged triple to a preimage of $v$. The image lies in $S$ and omits at most $\lfloor n/K\rfloor$ points of $S$ by the plateau. Thus, for $s=D-2m$,

$$
g_s(S)\le n\lfloor n/K\rfloor.
$$

Take $A$ to be the heavy states of $u$ if there are at least two. Otherwise take a pair in $S$ of distance greater than $s$, available by the preceding triple construction. In either case $a/2\le l=|A|\le n-a$ and $A$ needs at least $s$ steps to compress. By (2),

$$
\begin{aligned}
2s &\le (n-l+2)^2-(n-a-l)^2+n\lfloor n/K\rfloor\\
   &\le 2a(n-a)+4(n+1)+n\lfloor n/K\rfloor .
\end{aligned}
$$

Now $4a(n-a)\le n^2$ gives (1).

## Preparing the long-triple case

Fix $K=50000$, put $e=\lfloor n/K\rfloor$, and apply the plateau with

$$
L=2(K+1)+1,\qquad J=K2^K,\qquad b_0=n.
$$

Thus $n\le m\le Hn$ for the absolute constant $H=L^J$. For all sufficiently large $n$ we may use

$$
K(m+1)\le n^2,\qquad K3^K(2m+n)\le n^2.
$$

If $T\le2m$, (1) gives the result directly. Suppose then that $T>2m$ and, for a contradiction, that $60D>17n^2$. Let $a=b(m)$ and $h=b(T-1)$. Compressing the heavy states of a word attaining each maximum gives

$$
2(D-m)\le(n-a+2)^2,\qquad
2(D-T+1)\le(n-h+2)^2, \tag{3}
$$

respectively when $a\ge2$ and $h\ge2$. The first implies $1000a\le248n$: otherwise $2D\le (752n/1000)^2+4n+4+2m$, contradicting the size assumptions.

### A set almost closed under unique preimages

For a word $y$ and a set $F$, let $U_y(F)$ be the set of inputs mapping into $F$ that are unique in their fibre under $y$. Take $u$ of length at most $m$ attaining $a$. Start with $F=C=U_u(Q)$, of size $n-2a$. For every word $w$,

$$
|C\setminus Qw|\le \operatorname{defect}(wu)-a, \tag{4}
$$

since each missed singleton input costs a separate image point of $u$. In particular the loss is at most $\lfloor n/J\rfloor$ when $|w|\le 2(K+1)m$.

While some $y$ of length at most $2m$ has more than $e$ points of $U_y(F)$ outside $F$, enlarge $F$ by $U_y(F)$. There are at most $K$ enlargements. Each enlargement at most doubles the guarantee on the number of missed points, while reducing the guaranteed length horizon by $2m$: indeed

$$
|U_y(F)\setminus Qw|\le |F\setminus Qwy|.
$$

Consequently the final $F$ satisfies, for every $|y|\le2m$,

$$
|F\setminus Qy|\le 2^K\lfloor n/J\rfloor\le e,\qquad
|U_y(F)\setminus F|\le e,\qquad
\operatorname{defect}(y)\le a+e. \tag{5}
$$

Write $p=n-|F|\le2a$. If $|x|+m<T$, then (4) and $|F\setminus C|=2a-p$ give

$$
|F\setminus Qx|\le h+a-p. \tag{6}
$$

### Estimating the triple time

Let $E=G_{T-2m-1}$. Each vertex can receive a double within $n$ steps. All its neighbors in $E$ must be missing from the resulting image, so (5) gives maximum degree at most $a+e$, and at most $e$ neighbors in $F$ for each vertex. Summing degrees outside $F$ and using symmetry to count degrees in $F$ gives

$$
2T\le pa+2ne+4m+2. \tag{7}
$$

Here we used $g_{T-2m-1}(Q)\ge2(T-2m-1)$. Since $p\le2a$ and $1000a\le248n$, this yields $10000T\le616n^2$. The second bound in (3) now implies $1000h\le335n$: otherwise

$$
2D\le 2T+(665n/1000)^2+4n+4 < (17/30)n^2.
$$

### Counting the cost of holes

Set $M=G_{D-T-n}$, whose horizon is positive by (7) and the assumption on $D$. For each $v$, take a length-$T$ word producing a triple and follow it by at most $n-1$ letters sending that triple to $v$. Split the result as $xy$ with $|x|=T-m-1$. Then $|y|\le2m$, and (6) applies to $x$. Every neighbor of $v$ in $M$ is absent from $Qxy$.

Put $P=Qx$ and $B=Qy\setminus Py$, the extra holes due to the missing inputs of $P$. For every point of $B$ all its preimages under $y$ are absent from $P$. A point of $B\cap F$ costs two such preimages unless its preimage is unique. Hence

$$
\begin{aligned}
|B|+|B\cap F|
&\le |Q\setminus P|+|U_y(F)\setminus P|\\
&\le h+|F\setminus P|+e\\
&\le 2h+a-p+e.
\end{aligned}
$$

Denote by $d(v)$ the degree of $v$ in $M$ and by $d_F(v)$ its number of neighbors in $F$. For the initial holes $Q\setminus Qy$ use (5). As $2|B\cap F|\le |B|+|B\cap F|$, we obtain

$$
\begin{aligned}
2d_F(v)+p &\le 2h+a+3e,\\
2(d(v)+d_F(v))+2p &\le 4h+4a+6e.
\end{aligned}
$$

Sum the first estimate over $F$ and the second over $Q\setminus F$. The degree terms, before the factor two, count every edge twice, including edges across the cut. Again a pair of distance greater than the horizon exists. Thus

$$
4(D-T-n)+(n-p)p+2p^2
\le (n-p)(2h+a+3e)+p(4h+4a+6e).
$$

Combining with (7),

$$
\begin{aligned}
4D &\le n(2h+a)+p(2h+5a-n)-p^2+10ne+8m+4n+4\\
&\le 0.918n^2+0.910pn-p^2+10ne+8m+4n+4\\
&\le (0.918+0.455^2+22/50000)n^2 < (17/15)n^2 .
\end{aligned}
$$

All terminating decimals here are exact rationals. This is the desired contradiction.

## Removing strong connectivity

All targets of reset words form a nonempty closed strongly connected set: appending a word preserves the reset property, and every state reaches every reset target. The restriction is synchronizing. If this set has size at least the fixed threshold of the strongly connected bound, apply that bound inside it. Otherwise take any four starting states, send their images into it successively at cost at most $4n$, then reset the bounded-size restriction at bounded cost. For instance on $c$ states, track one distinguished state and merge each remaining image with its current image in turn at cost at most $(c+2)^2$ per merge by the pair bound. This gives the uniform result, including when $c<4$.

## Formal verification

[Lean 4 module](../../lean/Conjectures/RendezvousFourState.lean): `RendezvousFourState.rendezvous` gives the eventual bound with a shortest word and a four-element starting set. `RendezvousFourState.quarter` gives (1); the limiting corollary follows as above. The proof includes the ordered-pair interpolation, the pair paths, the closure argument and the reduction to reset targets. The transition function is total; even finiteness of the alphabet is unnecessary.
