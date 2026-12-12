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

**Prior work.** Degree zero is exactly the Chow polynomial, so the literal
conjecture already fails by [Bérczi–Coron–Eur–Li (BCEL), Theorem C](https://arxiv.org/abs/2610.17135v2).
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
$\underline{\mathsf H}_{N}^{i}(x)$. This is homology at monomial degree $d$
and exterior degree $i$, internal degree $d+i$. More explicitly, put

$$
K_{i,d}=\mathbb Q[\underline{\Sigma}_N]_d\otimes\bigwedge^i\mathbb Q^D
$$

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
degree $d-1$ monomial $\sigma$ of a preimage. Before restricting the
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

## Verification scope

The proof above uses only finite counts and rank bounds;
it does not require computing the matrices. The companion Lean theorem
`BinderVecchiRefinedHodgeRoots.rank_seven` proves the **finite matrix
implication**, not an end-to-end matroid formalization. Its `FlagComplex`
inputs are the two rational matrix pairs above in degrees one and three:
list retained basis vectors first, take `left` and `right` to index their
two flags, `wedge` their global wedge index, `erase` the deleted flag
index, and `contract` the column functional just described. It assumes
the complex, cycle and incoming entry identities, the degree-two size
bound on $b_2$, and the low coefficient identifications including $b_0=0$.
From these it proves the table compression and rank bound, the wedge
estimate, the arithmetic from the flag formulas, strict failure of
log-concavity and nonsplitting over $\mathbb R$. The finite geometry,
flag enumeration and identification with the actual Koszul complex
are proved on paper. `python3 verify.py` independently checks the
weak-pair expansion and the numerical bounds at $q=1024$, including
a corrupted-count rejection test.
