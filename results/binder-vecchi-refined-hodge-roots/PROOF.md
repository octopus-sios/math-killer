# Positive Koszul degrees fail in rank seven

**Result.** For each prime power $q\ge1024$ there is a simple, 3-connected
matroid $N$ of rank seven on $2(q^4+q^2+q+1)+1$ elements for which
**every** ordinary refined Hodge–Poincaré polynomial in the range

$$
1\le i\le q^2/8
$$

fails log-concavity at coefficient 2. In particular none has only real
zeros. Thus even if one excludes degree zero, the answer to
[Binder–Vecchi, Conjecture 1.5](https://arxiv.org/abs/2609.15946v1) is
negative, for every fixed positive Koszul degree. Here “ordinary” means
the **underlined** polynomial for the Bergman fan, not either augmented fan.
For example, $q=1024$ gives one matroid on $2\,199\,025\,354\,755$ elements
that works simultaneously for $i=1,\ldots,131072$. We make no assertion
about minimal rank or about all positive indices of a single matroid.

**Prior work & Lean scope.** Degree zero is exactly the Chow polynomial, so the literal
conjecture already fails by [Bérczi–Coron–Eur–Li (BCEL), Theorem C](https://arxiv.org/abs/2610.17135v2). In addition, **Dushyant Rajput / AltSlate** (Nov 28, 2026, [AltSlate-Labs/binder-vecchi-disproof](https://github.com/AltSlate-Labs/binder-vecchi-disproof), Theorems 1–3) previously claimed simultaneous bounded positive Koszul ranges via parallel extensions in connected rank $\ge 7$ (not simple) and via direct sum with $U_{2,m}$ in simple rank $\ge 9$, explicitly leaving simple ranks $7$ and $8$ open (exact Python checks, not Lean). Here, the Lean 4 formalization (`Example.counterexample` in [`Result.lean`](../../lean/Conjectures/BinderVecchiRefinedHodgeRoots/Result.lean), 11 modules) certifies **only** exterior index $i = 1$ in simple rank $7$ via the Frobenius-graph construction below (**not** 3-connected in Lean), while the simultaneous $1 \le i \le q^2/8$ simple 3-connected rank 7 affine-spread theorem is an audited written proof.
We use their affine spread matroid and the idea of truncating two copies.
The issue for positive degrees is that monomials now carry exterior factors,
and even large spaces of cycles could be lost to boundaries. We bound the
rank of the incoming differential by separating its dependence on the two
copies, without assuming vanishing of any connecting maps.

Simplicity matters here. Without it one can already lift a strict Chow
log-concavity failure to any fixed positive index by adding many parallel
copies of one element. Indeed the flat poset is unchanged, and the old
ambient space embeds by repeating that element's coordinate, sending old
ray vectors to new ones. The dual restriction splits with a kernel of
dimension $k$ for $k$ added copies. The kernel contributes a zero-differential
exterior factor, preserving monomial degree. Thus, writing $b_{j,d}$ for
the old Koszul homology dimension in exterior degree $j$ and monomial
degree $d$, the new coefficient at $x^d$ in index $i$ is
$\sum_{j=0}^i\binom{k}{i-j} b_{j,d}$. After division by
$\binom{k}{i}$ it tends to the Chow coefficient $b_{0,d}$, preserving
the strict failure for all sufficiently large $k$. The
construction below uses no parallel elements.

## Construction and counts

Use a packing of the lines of $\mathrm{PG}(3,q)$ into spreads (Denniston,
as cited in BCEL, Theorem 3.3). Thus each spread partitions the points,
and every line belongs to just one spread. There are $m=q^2+q+1$ spreads,
by counting the lines through a point. Use the simple rank-four matroid $M$
of BCEL, Construction 3.5 and Proposition 3.6. Its points are those of
$\mathrm{AG}(4,q)$ and one new point per spread. Its lines are affine lines
and two-point lines involving a new point. Its planes (hyperplanes) are:

* each affine plane, extended by the point of the spread containing its
  direction (a projective line);
* each triple with at least two new points.

To see the incidence rule directly, any two points span a unique line.
Given an affine line and a point off it, the plane is forced: for an
affine point take the affine span and extend it; for a new point take the
unique direction in its spread through the direction of the line, and the
translate through the line. For a mixed pair plus another affine point the
same rule applies to the two affine points and the new point. With at
least two new points the triple itself is the plane. Each listed plane is
closed under joining its points by lines. Consequently distinct planes
intersect in at most a line (two common points force the whole line and
any further point forces equality). Together with the empty and full sets
this gives the flat axioms: closure under intersections and, above each
proper flat, its covers partition the complement after removing that flat.

Take the direct sum of two disjoint copies of $M$ and a singleton coloop
$o$, then truncate from rank nine to rank seven to obtain $N$. Put
$D=2(q^4+m)$, so there are $D+1$ points. Proper flats are exactly the
direct-sum flats of rank at most six. Simplicity is preserved, and the affine lines witness nonuniformity. For a
bipartition with both sizes at least two, if neither rank drops, their
sum is at least nine by submodularity before truncation. If one drops it
becomes seven and the other is at least two. For a singleton side the
other still has rank seven. This proves 3-connectivity.

Write $Z$ for the number of weak pairs $F\subseteq F'$ of flats of $M$,
including endpoints. We will use

$$
Z\le 8q^8.
$$

Indeed, write $W=q^4+m$, $L=q^3(q^3+q^2+q+1)$,
$Y=q^4m+\binom{m}{2}$ for point, affine-line and other-line counts, and
$V=q^2(q^2+1)m$, $U=q^4\binom{m}{2}+\binom{m}{3}$ for extended and
triple plane counts. The affine counts follow by choosing a direction and
a translate (also BCEL, Lemma 3.8). Each extended plane has $q^2+1$
points and $2q^2+q$ lines; each triple has three of each. Thus

$$
Z=3+3(W+L+Y+V+U)+qL+2Y+(3q^2+q+1)V+6U.
$$

The initial $3$ counts the pairs using only endpoints. Each nonempty
proper flat gives three pairs by repetition or adjoining an endpoint;
the remaining terms count strict incidences between such flats.
In ascending order the coefficients of $6Z$ are
$(36,24,63,87,186,162,183,84,45)$.
The sum of coefficients below degree eight is $825$, so
$6Z\le (45+825/q)q^8<48q^8$.

## Cycles and projected boundaries

Use the Koszul complex over $\mathbb Q$ from Binder–Vecchi, Definitions
2.4 and 2.9. For the ordinary fan of an arbitrary loopless matroid see
also [Binder, Section 2.2, Definition 2.6](https://arxiv.org/abs/2412.05732v1)
with the full filter of nonempty proper flats. In the
lattice modulo the all-ones vector a ray for a nonempty proper flat $F$
has primitive vector $u_F=\sum_{a\in F}e_a$ modulo that vector, and cones
are chains of such flats. A monomial basis of the Stanley–Reisner ring
in degree $d$ consists of **weak** chains of length $d$ of these flats.
Index wedges in one fixed order throughout, using the dual basis $\ell_a=e_a^{\ast}-e_o^{\ast}$ for $a\ne o$. The differential is

$$
\partial(f\otimes w)=\sum_F x_F f\otimes\iota_{u_F} w,
$$

where, for $w=\ell_{a_1}\wedge\cdots\wedge\ell_{a_k}$,

$$
\iota_v w=\sum_{s=1}^k(-1)^{s-1}\ell_{a_s}(v)
\,\ell_{a_1}\wedge\cdots\wedge\widehat{\ell_{a_s}}\wedge\cdots\wedge\ell_{a_k}.
$$

This follows by the derivation rule on the exterior generators. The
contraction is linear in the ray vector. All signs come from the wedge,
not the ordering of the commuting flat variables.

Fix $i$ in the stated range (in particular $i\le D+1-7$), put
$B=\binom{D}{i}$, and write $b_d$ for the coefficient of $x^d$ in
$\underline{\mathsf H}^i_N(x)$. This is homology at monomial degree $d$
and exterior degree $i$, internal degree $d+i$. More explicitly, put
$K_{i,d}=\mathbb Q[\underline{\Sigma}_N]_d\otimes\bigwedge^i\mathbb Q^D$
using the indicated dual basis. Write $P$ and $Q$ for the consecutive
differentials

$$
K_{i+1,d-1}\xrightarrow{P} K_{i,d}\xrightarrow{Q} K_{i-1,d+1}
$$

(with negative degrees zero). Then $QP=0$ and
$b_d=\dim K_{i,d}-\operatorname{rank}P-\operatorname{rank}Q$.
In particular $b_0=0$: for each nonzero wedge coefficient choose a member
$a$ of its index set. Contraction by the singleton ray for $a$ detects it
without cancellation, since $\ell_b(u_{\{a\}})=\delta_{ab}$ for
$a,b\ne o$, and distinct singletons give distinct monomials.

In degree two there are at most $3Z^2$
monomials by projecting to the three summands, with three weak pairs
in the singleton lattice. Hence

$$
b_2\le 3Z^2 B\le 192q^{16}B.
$$

For $d=1,3$ select a family $T_d$ of strict flags of $M$:

* $T_1$ consists of planes formed by one affine and two new points;
  $A=|T_1|=q^4\binom{m}{2}\ge q^8/2$.
* $T_3$ consists of flags affine point, affine line, extended plane;
  $C=|T_3|=V(q^2+q)q\ge q^9$.

Let $T=T_d$, $t=|T|$. Each ordered pair $a,b\in T$ gives a flag of
$N$ by termwise union $F_j=a_j\sqcup b_j$. Its top $G=F_d$ is a
rank-six hyperplane omitting $o$. These flags are distinct because the
two projections recover the pair. If a variable multiplies their monomial
nontrivially, its flat must be comparable to $G$, hence contained in $G$
since $G$ is maximal proper. Its ray is annihilated by all $\ell_{a'}$
with $a'\notin G\cup\{o\}$. Therefore the following basis vectors are cycles:

$$
x_{F_1}\cdots x_{F_d}\otimes\bigwedge_{a'\in J}\ell_{a'},
\qquad |J|=i,\qquad J\cap(G\cup\{o\})=\varnothing.
$$

For each flag put $h=2(q^2+1)$ and enlarge $G$ if necessary to
any $h$-element subset of the $D$ points other than $o$. Retain the
$\binom{D-h}{i}$ wedges avoiding this enlarged set. This is at least
$7B/8$, since the fraction meeting it is at most
$h\binom{D-1}{i-1}/B=hi/D\le1/8$. Thus we have
$t^2\binom{D-h}{i}$ distinct coordinate vectors killed by $Q$.

Project onto these retained coordinates. We claim the projected
boundary space has dimension at most

$$
2d\,t\,Z_d B,\qquad Z_1=1,\quad Z_3=Z.
$$

In fact let $w_\sigma$ be the arbitrary exterior $(i+1)$-vector at the
degree $(d-1)$ monomial $\sigma$ of a preimage. Before restricting the
wedge coordinates, the output at the selected monomial is

$$
\sum_{j=1}^d
\left(\iota_{u_{a_j}}+\iota_{u_{b_j}}\right)
w_{(a\setminus j)\sqcup(b\setminus j)} .
$$

Here deletion removes position $j$, the union is termwise, and both
component vectors are embedded in the ambient quotient. Strictness
ensures the only possible input monomials come from these deletions.
For $d=1$ the deletion label is the empty flag. For $d=3$ use one fixed
numbering of all $Z$ weak pairs, common to all positions and both copies.
Thus even for different positions the two deletion labels determine the
same input monomial whenever the labels agree.

The first term at position $j$ depends only on the **full** flag $a$
and the **deleted** flag $b\setminus j$; crucially, it does not need
$b_j$. This gives at most $tZ_d$ labels, each carrying a vector in
dimension $B$. The second term exchanges roles. Adding their contributions
and then restricting to good wedges is a fixed linear map from the space
of these tables, proving the rank bound. Restricting only at the end
avoids any independence assumption about which wedges are good.

Explicitly, in a column of $P$ the source has one basis wedge at one
monomial and zero elsewhere. For each pair of deleted flags, each
column, and each of the $B$ output wedges, the corresponding scalar
component of $\iota_v w_\sigma$ is a linear functional of $v$ (take zero
for unused pairs). Thus summing the two ray contributions really is a
lookup followed by addition, even when the retained wedge indices vary
with the row.

Let $S$ be the span of the retained cycles and $\pi$ the projection.
As $\pi$ is injective on $S$, the dimension of $S\cap\operatorname{im}P$
is at most $\operatorname{rank}(\pi P)$. The image of $S$ in homology
therefore gives

$$
b_d\ge B(7t^2/8-2d\,t\,Z_d)\ge Bt^2/2,
$$

since $2/A\le4/q^8$ and $6Z/C\le48/q$. We obtain

$$
b_1\ge B q^{16}/8,\qquad b_3\ge B q^{18}/2,\qquad
b_2^2<b_1 b_3
$$

by $16\cdot192^2<1024^2$. No determination of the other Betti numbers
is needed. Indeed, if the polynomial split over the reals then so would
its quotient by $x$. For a real split polynomial with first coefficients
$c_0,c_1,c_2$ one has $c_1^2-2c_0c_2\ge0$: multiplication by $x-a$
changes this expression to $c_0^2+a^2(c_1^2-2c_0c_2)$, starting with
a constant. Taking $(c_0,c_1,c_2)=(b_1,b_2,b_3)$ gives a contradiction.

## An independent construction for degree one (formalized)

We give a second proof for the first positive Koszul degree. It still
works in rank seven but **does not require a projective line packing**.
Here and in the Lean theorem, the ground set can be any finite type (use
a bijection to $[n]$). Fix a prime $p\ge 2^{26}$, put $K=\mathbb F_{p^2}$
and write $f(x)=x^p$. There are ordinary points $(x,y)\in K^2$ and tips
$[c]$ indexed by $c\in K$. A **beam** in $K$ is a set

$$
B(s,t)=\{x:f(x)=sx+t\}
$$

with at least two elements. Each pair of distinct abscissae determines
exactly one beam by interpolation. Each beam has at most $p$ elements.
Also $f(s)s=1$ and $f(t)=-f(s)t$, by applying $f$ twice and comparing
coefficients at two distinct abscissae. Hence there are at most
$(p+1)p$ beams by the polynomial root bound.

Use the following planes:

* a wall $B\times K$ over each beam;
* a graph $y=a+bx+cf(x)$ together with $[c]$, for $a,b,c\in K$;
* a stack $\{x\}\times K$ together with any one tip;
* every triple with at least two tips.

For two ordinary points over distinct abscissae let $y=A+Bx$ be
their linear interpolant and $f(x)=sx+t$ the corresponding beam
equation. Their planes are exactly the wall and the pencil

$$
y-(A+Bx)=c(f(x)-(sx+t))
$$

with the corresponding tips. A third point lies on all these planes
(if ordinary and on both interpolants), or just one. For two distinct
points over the same abscissa $x$, use all walls through that fiber
and all stacks over $x$: again every third point is in all planes
through the pair or just one. Two ordinary points and a tip lie on
exactly one plane; the same holds for any triple with at least two tips.

In particular, each pair is covered and adding a third point either
imposes no condition or singles out a plane. Every plane is proper and
contains a triple determining it (on a wall take two points of one
fiber and a point of another). Put the line through a pair equal to
the intersection of its planes. At least two planes pass through each
pair, by adding a point outside the first plane. Thus any other pair on
its line has the same line: each member of the first pair is in at least
two planes through the second and therefore all of them. A plane is not
contained in a line since it has a determining triple. These facts give
the graded flat axioms for the empty set, points, lines, planes and top:
rank strictly increases with proper inclusion, and adjoining a point
outside a flat gives a least larger flat of the next rank. This is the
simple rank-four matroid used in the second proof.

For clarity, these axioms suffice without a representation theorem.
Intersections are flats: starting at the empty flat, successively adjoin
points in the intersection until it is exhausted. The resulting closure
satisfies exchange since adjoining any new point of a one-rank extension
gives that very extension. Chains obtained by successive adjunction show
that the grading is matroid rank. The Lean structure `Flats`
uses these axioms, including singleton flats and least extensions, and
proves binary intersection closure. As above, take two copies and a
coloop and truncate to seven. This gives a simple matroid on
$2(p^4+p^2)+1$ points. The very same rank-sum argument also gives
3-connectivity (not needed or asserted by the Lean theorem).

### Checking the estimates

Write $Z'$ for the number of comparable ordered flat pairs in this
second rank-four example. Here is a redundant cover proving
$Z'\le 256p^8$.

* On a wall, lines are fibers or intersections with the graphs
  $y=a+bx$ (tip omitted), so at most $p^2+p^4$ possibilities.
  On a graph with its tip there are at most $(p+1)p+p^2$ lines:
  intersections with walls and lines joining an ordinary point to the tip.
  Both descriptions follow directly from the pencil. On stacks and
  triples, just bound lines by ordered point pairs.
* Thus for pairs ending at a plane, the number is at most

$$
\begin{aligned}
 &(p+1)p(2+p^4+p^2+p^4)\\
 &+p^6(2+1+p^2+(p+1)p+p^2)\\
 &+p^4(2+1+p^2+(1+p^2)^2)+14(p^8+p^6)
 \le 100p^8.
\end{aligned}
$$

* For pairs ending strictly below a plane rank add at most
  $1+2n_0+3n_0^2$ where $n_0=p^4+p^2$: a line containing a
  designated point is recovered from that point and one more.
  This totals at most $126p^8$. Pairs ending at the top add at most
  that total plus one, by recording each proper flat paired with itself.

Short flags are triples with one ordinary point and two tips, regarded
as single planes. There are $s\ge p^8/4$ of these. Long flags consist
of a graph, its intersection with a wall, and a marked ordinary point on
that intersection. The graph recovers its three parameters by the tip
and evaluation at zero and one. The intersection projects onto the beam.
There are at least $p^3/2$ marked beams, since they cover $p^4-p^2$
ordered pairs of distinct abscissae (first one marked) with at most $p$
pairs per marked beam. Thus there are $t\ge p^9/2$ long flags.

Take all ordered pairs of short flags or of long flags, combining them
layerwise as in the first proof. Use only exterior degree one. In the
**first** copy take all ordinary points with ordinate different from that
of the graph at the chosen abscissa, or, for a short flag, different from
the one listed ordinate. This gives $w=p^2(p^2-1)\ge p^4/2$ choices per
flag pair, all outside its top. As before they give cycles. The ambient
exterior dimension is now $D'=2n_0\le 4p^4$. The same compression by
deletion gives

$$
s^2 w\le b_1+2sD',\qquad
t^2 w\le b_3+6tZ'D',\qquad b_2\le 4(Z')^2 D'.
$$

Here we even allow all four bit pairs for the extra coloop. The stated
prime bound gives $s\ge32$ and $t\ge96\cdot256p^8$. Consequently

$$
b_1\ge p^{20}/64,\qquad b_3\ge p^{22}/16,\qquad
b_2\le 2^{20} p^{20}.
$$

Thus $b_2^2<b_1b_3$ since $p^2>2^{50}$. This proves nonsplitting by
the same argument at zero.

## Verification scope

`BinderVecchiRefinedHodgeRoots.Example.counterexample` is the Lean
counterexample for **the second construction, index one**. It constructs
the graded flats and both adjacent Koszul matrices, proves their product
is zero and proves the rank formula for the dimension of the quotient
of cycles by boundaries (`H₁`, `hodge`). More precisely,
`Mon` uses multisets of nonempty proper flats with comparable support;
`entry` is multiplication by a character in this basis. The incoming
columns for a monomial use all ordered pairs of characters with alternating
signs. This is a spanning list for the exterior square, so the image
and hence the rank are unchanged. These are coordinate definitions; there
is no appeal to a numerical rank oracle or to a toric comparison theorem.

The theorem rules out a split polynomial with the prescribed sequence
of dimensions and also proves nonsplitting for **every** cutoff retaining
degrees zero through three. No bound on the degree, nor even a separate
finite-support theorem for Koszul homology, is needed for this negative
statement. It does not formalize the geometric comparison with singular
cohomology, which is not part of the polynomial's Koszul definition.

Here is also a direct check on paper that these coefficients vanish in
high degrees. Filter by support size: the subspaces spanned by terms
whose monomials use at least $k$ distinct variables form a subcomplex,
since multiplication never decreases support. In the successive quotient
for size $k$, each fixed chain of $k$ distinct flats contributes the
ordinary Koszul complex of the restricted characters on the polynomial
ring in those $k$ variables, shifted in monomial degree by $k$ (factor
out the product of those variables). The rays of a strict chain are
independent modulo the all-ones vector: compare coordinates on successive
differences, including the nonempty complement. Thus a change of character
basis makes the restricted sequence the variables followed by zeros.
The variables form a regular sequence, so the resulting homology is
supported only in monomial degree $k$, including the free exterior factor
from the zeros. As $k\le6$, the long exact sequences in each fixed
internal degree give vanishing for $d>6$ in rank seven. In particular
the polynomial is among the finite cutoffs just discussed.

The original `BinderVecchiRefinedHodgeRoots.rank_seven` remains a
**matrix implication** for the stronger simultaneous range in the first
construction. Its geometric and Koszul inputs for that range are proved
on paper only. `python3 verify.py` checks the first construction's
weak-pair expansion and the numerical bounds at $q=1024$, including a
corrupted-count rejection test.
