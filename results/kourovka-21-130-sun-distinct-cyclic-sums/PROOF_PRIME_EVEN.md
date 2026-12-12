# Distinct cyclic adjacent sums for every subset of a prime cyclic group

**Partial solution of [Kourovka Notebook 21.130](https://arxiv.org/abs/1401.0300v51), Z.-W. Sun** ([statement](SOURCE.tex); also [Sun, Conjecture 3.3(i)](https://arxiv.org/pdf/1309.1679#page=9)).

**Theorem.** For a prime $p$, every set $A\subseteq\mathbb Z/p\mathbb Z$ of size $n>2$ has a cyclic listing whose $n$ neighboring sums, **including the closing sum**, are pairwise distinct.

The new case treated here is arbitrary **even** size. There is no density or spacing assumption. The same conclusion holds for subsets of finite abelian groups admitting a homomorphism to a prime cyclic group injective on the subset: lift the listing. We do not settle the conjecture for all finite abelian groups of odd order.

For comparison, [Mosahab, Theorem 1.1](https://doi.org/10.2139/ssrn.7166164) treats initial intervals in cyclic groups. The odd index order below is the one in his Proposition 3.2 up to rotation. Whole odd-order abelian groups and single deletions are covered by harmonious and $R$-harmonious orderings ([Beals et al.](https://doi.org/10.1016/0097-3165(91)90034-E)); see also [Müyesser and Pokrovskiy, Theorem 6.9](https://doi.org/10.1007/s00222-025-01328-x) on rainbow paths for large groups with very few vertices and colors omitted.

Sun [asked specifically about the prime case](https://mathoverflow.net/q/363834). The [Lean proof](../../lean/Conjectures/SunEvenPrimeCycles.lean) establishes the theorem as `SunEvenPrime.prime_cyclic` and the lifting statement as `SunEvenPrime.of_projection`. Both use [the cyclic listing definition](../../lean/Conjectures/SunCyclicSums.lean), which requires a bijection on the first $n$ indices, equality of entries at $n$ and zero, and injectivity of the adjacent sums on those first $n$ indices.

## Strategy

Weave the lower and upper halves of the sorted set into a path. Its sums are strictly increasing in a short interval. If the closing sum always collides, its collision index moves forward as we rotate the cut. Its **average step is two**. Constant step two will force periodic gaps. A step of one will force all gaps to be at most two, by local changes at the ends of the weave. We can rule out both conclusions by choosing the coordinates first.

## Setup

Write $a_i$ for the sorted integer lifts, extended to all integer indices by $a_{i+n}=a_i+p$. Write $G_i=a_{i+1}-a_i$. For $n<p$, a period $d$ of the gaps must satisfy $n\mid d$: otherwise $\gcd(n,d)$ is a proper period dividing $n$, so $p$ is the sum of several identical blocks, impossible since the block count is between $2$ and $n<p$.

If $n=2r+1$, use

$$
a_r,a_0,a_{r+1},a_1,\ldots,a_{2r-1},a_{r-1},a_{2r},a_r,
$$

with the start repeated for closure. The sums increase strictly from $a_r+a_0$ to $a_r+a_{2r}$, a span less than $p$. (For $r=1$ the listing is $a_1,a_0,a_2,a_1$.)

Now $n=2r$, $r\ge2$. If $n=p-1$, translate the missing member to zero and list the powers of a primitive root $b$. The sums are those powers multiplied by $1+b\ne0$. Otherwise scale by the inverse of the difference of two missing members. This puts two missing residues next to one another, so **at least one gap is at least three**. Both changes of coordinates preserve distinctness of the sums.

Suppose there is no desired cycle. Introduce the doubly infinite weave and its edge sums:

$$
 U_{2i}=a_i,\qquad U_{2i+1}=a_{i+r},\qquad S_j=U_j+U_{j+1},\qquad H_j=S_{j+1}-S_j=U_{j+2}-U_j.
$$

Thus $H_{2i}=G_i$ and $H_{2i+1}=G_{i+r}$. The $S_j$ strictly increase, with $S_{2i+n}=S_{2i}+p$ and $S_{j+2n}=S_j+2p$.

The path on $U_{2i},\ldots,U_{2i+n-1}$ visits every member once, with sums from $S_{2i}$ to $S_{2i+n-2}$ in an interval of length less than $p$. Its closing sum is

$$
 D_i=a_{i-1}+a_i+p,\qquad S_{2i}<D_i<S_{2i+n-2}.
$$

Hence $D_i=S_{F_i}$ for some unique $2i<F_i<2i+n-2$. In particular $F_i$ increases strictly and $F_{i+n}=F_i+2n$. Either $F_{i+1}-F_i=2$ throughout or there is a step of one.

## Constant step two

Here $F_i=2i+c$ with $c=r-1$: indeed the sum of $D_i-S_{2i}=a_{i+n-1}-a_{i+r}$ over a period is $(r-1)p$, and each of the $c$ increments from $S_{2i}$ to $S_{2i+c}$ sums to $p$ over the cuts $i$.

If $r=2$, then $D_i=S_{2i+1}$ gives $G_i=G_{i+2}$, impossible. Take $r\ge3$. Put $B_i=a_{i+r}-a_i$, so $B_{i+r}=p-B_i$. We claim $B_{i-1},B_i,B_{i+1}$ cannot all coincide.

* For odd $r$, the collision index is even, so $D_{i+r}=D_i+p$. Thus $B_{i-1}+B_i=p$, ruling out even two consecutive equal values.
* For $r=2s$, the collision reads $a_{i-1}+a_i=a_{i+s}+a_{i-s-1}$. Thus $T_i=a_{i+s}-a_i$ has period $s+1$, as well as $4s$, hence also period four. So $B_i=T_i+T_{i+s}$ has period four. If $r$ is divisible by four this contradicts $B_{i+r}=p-B_i$ outright; otherwise $B_{i+1}=p-B_{i-1}$.

Consequently either $G_i\ne G_{i+r}$ or $G_{i-1}\ne G_{i-1+r}$. In the first case swap the first and third vertices of the path at cut $i$. This exchanges the first two sums and replaces the third by $S_{2i}+G_{i+r}$, strictly between the old first and third and different from the second. The new closing sum

$$
 E_i=a_{i-1}+a_{i+1}+p=D_i+G_i=D_{i+1}-G_{i-1}
$$

is strictly between $D_i$ and $D_{i+1}$. As $c\ge2$, it cannot hit the changed sums. In the second case do the same from the last end of the path at cut $i+1$; the two gaps there are $G_{i-1},G_{i-1+r}$, and the changed sums are at least $D_{i+1}$. In either case all sums are in an interval of span less than $p$ (between $S_{2i}$ and $S_{2i+n}$, with the upper endpoint excluded, or the corresponding interval for cut $i+1$). The new closure must therefore be the only original sum strictly between the two collisions, $S_{F_i+1}$.

It follows that $G_i=H_{F_i}$ for every $i$. For $r=2s+1$ this gives $G_i=G_{i+s}$; for $r=2s$ it gives $G_i=G_{i+s-1+r}$. Both are impossible periods.

## A step of one

Fix such a cut and renumber it as $i=0$. Let $t=F_0$, $g=H_0=G_0$, $k=H_{n-1}=G_{n-1}$. Then

$$
 S_t=D_0,\qquad S_{t+1}=D_1,\qquad H_t=g+k,\qquad E_0=S_t+g.
$$

The path on $U_0,\ldots,U_{n-1}$ can be modified by permuting a prefix so it starts at $U_2$, retaining the last vertex of the prefix. This makes its closing sum $E_0$. We have $1\le t\le n-3$, so the prefix ending at $U_{t+2}$ is available. If we could permute this prefix to have distinct sums in $[S_0,S_{t+1}]$ avoiding $E_0$, we would be done by appending the remaining vertices unchanged.

The same applies at the other end, by taking the path at cut one, reversing and negating it: $-U_{n+1},-U_n,\ldots,-U_2$. Its edge sums are $-S_{n-j}$ at indices $j$, the gaps are $H_{n-1-j}$, and the new closing sum would be $-E_0$. The parameters become $n-1-t,k,g$ in place of $t,g,k$.

We prove the following local claim separately.

> **Prefix lemma.** Let $u_0,\ldots,u_{t+2}$ be numbers with strictly increasing neighboring sums $s_j=u_j+u_{j+1}$, increments $h_j=s_{j+1}-s_j$, $t\ge1$, $h_0=g$, $h_t=g+k$, $k>0$. Suppose there is no permutation starting at $u_2$ and ending at $u_{t+2}$ with distinct sums in $[s_0,s_{t+1}]$ avoiding $s_t+g$. Then the first $\min(3,t)$ increments are $g$. Except when $t=4$, every $h_j$ for $j<t$ is $g$ or $2g$; also $k=g$ or $k=2g$ unless $t=3,4$. For $t=4$ we have $h_3=k$ or $(h_3,k)=(2g,g)$. For $t=5$ with $k=2g$ we have $h_4=2g$; for $t=7$ we have $h_4=h_6=g$; for $t=9$ with $k=2g$ we have $h_8=2g$.

Apply this in both directions. If $g\ne k$, exchange the directions if needed so $g<k$. Write $v=n-1-t$. The reverse claim gives $v=3$ or $4$. Now

$$
 \sum_{0\le j<t,\ j\ {\rm even}} H_j
= \sum_{t\le j<n-1,\ j\ {\rm odd}} H_j
$$

by $S_t-S_0=D_0-S_0=a_{n-1}-a_r$ (in reversed coordinates the same identity follows by applying it to the lifts $a_i^{\prime}=-a_{n-i}$). If $v=3$, then $t$ is even and the right side is just $k$. The first two even-indexed terms on the left, if present, are $g$. Thus $t=2$ is impossible, and for $t\ge6$ the left exceeds $2g$, whereas $k=2g$ by the lemma. This leaves $t=4$ and $k=2g$. The full gap word is then

$$
 (H_0,\ldots,H_7)=g(1,1,1,2,3,2,2,2),
$$

of even sum, impossible since these are the $n$ circular gaps in a different order.

If $v=4$, then $t$ is odd and the right side is $H_t+H_{t+2}=g+2k>3g$. Hence $t\ge5$, so $k=2g$ and the right side equals $5g$. Since each term on the left is at least $g$, we need $t\le9$. For $t=5$ the left is at most $4g$ and for $t=7$ it equals $4g$ by the lemma. For $t=9$ the last term is $2g$, giving at least $6g$. This rules out the other case too.

So $g=k$. All gaps are $g$ or $2g$, whence $g=1$ since they sum to the prime $p$. This contradicts the choice of coordinates and proves the theorem subject to the prefix lemma.

## Proof of the prefix lemma

We use short permutations, given as strings of zero-based vertex indices. A string ending in $j+2$ permutes the vertices through that index. We may leave the rest unchanged. All our strings preserve index parity. Since $u_{i+2}-u_i=h_i>0$, all their sums are in $[s_0,s_{j+1}]$. Thus **failure** of a string means two of its sums agree or, only when $j=t$, a sum equals $s_t+g$. We give the arithmetic explicitly, subtracting $s_0$ and measuring sums and gaps in units of $g$, so that $s_0=0$ and $h_0=1$ below.

The string $2103$ gives $1,0,h_1$. Thus if $t=1$ we must have $h_1=2$; otherwise $h_1=1$. In the latter case $23014$ gives $2,1,0,1+h_2$. Thus if $t=2$ we must have $h_2=2$; otherwise $h_2=1$. This proves the claim through $t=3$.

Let $t\ge4$ and write $x=h_3$, $y=h_4$. Use the following strings:

| Order | Sums |
|---|---|
| $2541036$ | $2+x,3+x,2,0,1,3+y$ |
| $2105436$ | $1,0,1+x,3+x,3,3+y$ |
| $2501436$ | $2+x,1+x,0,2,3,3+y$ |

Failure of the first gives $x=y$, $x=1+y$, or (only for $t=4$) $y=1+x$, since the forbidden sum then is $4+x$.

* If $x=y$, the third forces $x=1$ or $2$.
* If $x=1+y$, the second forces $x=2$, $y=1$.
* If $y=1+x$, then $t=4$ and $x=k/g$.

Since $h_t>1$, this proves the claim at $t=4$, including its assertion on $h_3$. For $t>4$ we are left with $(x,y)$ equal to $(1,1),(2,1)$ or $(2,2)$.

If $x=y=2$, the string $23016547$ has sums

$$
2,1,0,4,7,5,5+h_5.
$$

Failure gives $h_5=2$ or (only if $t=5$) $h_5=3$. For $t\ge6$ use $270341658$, with sums

$$
6,5,1,3,2,4,7,7+h_6.
$$

These are distinct. Failure requires $t=6$ and $h_6=3$ (the forbidden sum is $10$). This finishes this case, including the extra assertion at $t=5$.

Finally suppose $y=1$. Apply the lemma inductively to the suffix starting at index four with parameter $t-4$. Indeed a successful suffix, starting at index six, could be preceded by $2301$: the three internal sums are $2,1,0$, and the linking sum $u_1+u_6$ equals $s_3$ because $h_4=h_1$. Thus the first four sums are exactly $s_0,\ldots,s_3$ in some order, strictly below the suffix sums and the forbidden value.

For $t=5$ the suffix parameter is one so $k=g$; for $t=9$ the extra assertion follows directly from that at suffix parameter five. The only remaining exceptions are $t=7,8$, where the suffix parameter is three or four. Then $h_4=h_5=h_6=1$.

* If $x=1$, use $2105438769$, giving $1,0,2,4,3,5,7,6,6+h_7$. Failure gives $h_7=1$ or (only for $t=7$) $h_7=2$.
* If $x=2$, use $2301876549$, giving $2,1,0,4,8,7,6,5,6+h_7$. Failure gives $h_7=1,2$ or (only for $t=7$) $h_7=3$, since the forbidden value then is $9$.

Thus for $t=7$ we have $k/g=1$ or $2$, and for $t=8$ we have $h_7=1$ or $2$, so also $k/g=1$ or $2$ by the suffix assertion at four. This completes the induction.
