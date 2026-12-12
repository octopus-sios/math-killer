# A symmetry obstruction to (15,36) distance-biregularity

**Scope: partial theorem.** This does not exclude arbitrary arrays.

I use Fernández, Ihringer, Lato and Munemasa, *New Constructions of Distance-Biregular Graphs*, [arXiv:2504.21488v4](https://arxiv.org/abs/2504.21488v4), conventions of §2 and the yellow entry in §7 with 216 and 90 vertices. The two rows of the array are

$$
(15;1,3,28,15),\qquad (36;1,6,14,36).
$$

**Theorem.** No such graph has an automorphism group transitive on the 216 vertices of degree 15, nor one transitive on the 90 vertices of degree 36. More strongly, no 3-group of automorphisms has all orbit lengths on the 216 vertices divisible by 27. Also, the only possible prime divisors of the automorphism group order are 2, 3 and 5.

The proof below works for all candidate graphs, not just the previously known halved graph. In particular it excludes constructions by cosets in arbitrary groups acting transitively on the 216 points, even if they permute the directions. It includes a finite check on actions of two groups of order 27 and separate checks for groups of orders 180 and 360. Run `python3 verify.py` (standard library).

## From graphs to arrays

The distance partition sizes starting at the two kinds of vertices, computed by counting edges between successive parts, are respectively
$1,15,175,75,40$ and $1,36,84,180,5$. Regard the 90 vertices of degree 36 as blocks on the 216 points. Distinct blocks intersect in zero or six points. For a block $B$, the five blocks disjoint from it partition its complement: each point outside $B$ lies in exactly $15-14=1$ such block by $c_3^Z$. Thus disjointness defines 15 parallel classes of six, intrinsically. Each point gives a word of length 15 over six letters. Every pair of positions displays every ordered pair of letters six times (orthogonal array, OA). Distinct words agree in zero or three positions. Conversely this OA with those agreements gives the required graph: from a point to a nonincident block, $14\cdot 6/3=28$ points of the block are at distance two from that point, and the other counts follow from the partitions and agreements.

Let $H$ be the adjacency matrix for pairs agreeing nowhere, and $N$ the point-by-block incidence matrix. Then

$$
H=4I+J-NN^t/3 .
$$

Functions on words constant everywhere, those spanned by the 15 spaces of zero-sum single-position functions, and the orthogonal complement of those two spaces give the eigenspaces for $40,-8,4$. Indeed the spaces indexed by positions are mutually orthogonal by the OA, and their projections are the centered same-letter matrices divided by 36. We write $V$ for the 75-dimensional middle space.

## Elements fixing all but at most one triple of positions

We show that no order-three element $g$ induces zero or one 3-cycle on the positions. Put $k=0,1$ for these cases, $n=15-3k$. Among the fixed positions, let $a$ have three fixed letters, $b$ have six; the others have none. Write $F$ for the fixed-word count. For a nonfixed word let $j$ be the number of fixed letters it uses on the fixed positions and let $m_j$ count these words. Thus $b\le j\le a+b$ and $0\le j\le3$ when $m_j>0$. If $F>0$ then $a+b=n$. With $s=3a+6b$ and $q=9a+36b$ the OA gives

$$
F+\sum_j m_j=216,\qquad
nF+\sum_j j m_j=36s,\qquad
n(n-1)F+\sum_j j(j-1)m_j=6(s^2-q).
$$

For $k=1$ relabel the moving triple so $g$ rotates without changing letters. This triple contributes zero, one or three agreements, so $m_1=0$ and exactly the $m_2$ words have two equal letters there. If $T$ are constant on the triple, $3T+m_2=108$ by the OA and $F\le T\le F+m_0$. For $k=0$ both $m_1,m_2$ vanish. The nonnegative solutions in multiples of three for $F,m_j$, dropping the identity, are as follows (loop over $a,b,F,m_3$ as in `moments`):

$$
\begin{array}{c|cc|r|rrr}
k&a&b&F&m_0&m_2&m_3\\\hline
0&0&0&0&216&0&0\\
0&0&3&0&0&0&216\\
0&5&0&0&36&0&180\\\hline
1&0&0&0&216&0&0\\
1&1&2&0&0&108&108\\
1&4&0&0&36&108&72\\
1&5&0&0&36&0&180
\end{array}
$$

Take one representative from each of the 72 orbits. At the $L=n-a-b$ positions with no fixed letter record a sign vector $u$ distinguishing the two 3-cycles of letters. At the $a$ mixed positions record $w_i=1$ if moving, $0$ otherwise. These $L+a$ binary variables are uniform and pairwise independent over the representatives by the OA and invariance. For $k=1$ also record the multiplicity vector of the three letters in the moving triple, reduced modulo 3 and then modulo the constants. It gives $v$ in

$$
E=\{x\in\mathbb F_3^6:\sum x_i=0\}/\langle \mathbf 1\rangle,
$$

a nondegenerate four-space under the dot product, determinant $-1$ (use the first four differences $e_i-e_6$ as basis). For $k=0$ omit $v$ and this summand entirely.

The sum of the agreements of $x$ with the three translates of $y$ is divisible by three, even for $x=y$. Modulo 3 this gives

$$
2u\cdot u'+w\cdot w'+v\cdot v'+2L=0,
$$

since a match of two sign choices contributes $(1+u_i u_i')/2$, two moving letters in a mixed position contribute one, and common fixed letters contribute three. Hence the span of these vectors, with a final constant coordinate 1 of coefficient $2L$ when nonzero modulo 3, is totally isotropic. Its dimension is at most half the ambient dimension, rounded down. In dimension $2r$ equality would require determinant $(-1)^r$: in a basis starting with the isotropic half the block off-diagonal is invertible, giving this determinant up to squares. Recall also that an affine rank $d$ family of binary vectors has at most $2^d$ distinct members, by choosing $d$ information coordinates.

* $k=0$, $a=0$. The signs are distinct: equal signs would give at least $L\ge12$ agreements summed across two distinct orbits, more than nine. For $L=12$ rank at most six is impossible. For $L=15$ rank is at most seven. No nontrivial ternary linear dependence of at most seven sign columns is possible. Indeed lift the coefficients to signs, so the real sum of $h$ signed columns takes only multiples of three, with mean square $h$ by pairwise independence. For $h\le7$ only $h=6$ is possible by parity and size. Then 12 rows must have all six signed entries equal (sum $\pm6$). Five of these columns are independent as there is no shorter relation; extending them to an information set allows at most $2\cdot 2^{7-5}=8$ such rows. Thus any seven columns are independent. In such a basis every other column must use all seven coefficients. Two such expansions, added or subtracted to cancel at least four coordinates, give a forbidden short relation.
* $k=0$, $a=5$. The space has dimension 16, so rank at most eight. We use here and below that any four of the pairwise independent binary variables have affine rank four over $\mathbb F_3$. Otherwise after converting to signs and possibly adjoining a constant sign the same mean-square argument would give a relation of length at most five. On fixing all $w_i=1$ we therefore have dimension at most $8-1-4=3$ including the loss for the constant coordinate. Yet $m_0/3=12$ orbits occur with distinct signs since $L=10$.
* $k=1$, $a=4$ or $5$. The rank is at most eight in dimension 17. On fixing the mixed bits all moving there are again 12 orbits, with distinct sign vectors since $L+a=12$. The same affine dimension bound three is impossible.
* $k=1$, $a=1$. Here $L=9$, and the dimension is 14 of determinant $2^9(-1)=1$ over $\mathbb F_3$, so rank at most six. For $w=1$ there are 36 distinct $u$ since a repetition gives at least ten agreements across shifts. Thus projection to $(u,w)$ has rank at least six and is injective on the span. When $w=0$ the moving triple is all distinct. A repetition of $(u,w)$ would force identical $v$, hence equal three-subsets (their binary incidence vectors cannot differ by a nonzero constant modulo 3), giving at least twelve agreements across shifts. Thus there are 72 distinct binary vectors in rank six, impossible.
* $k=1$, $a=b=0$. The dimension is 16 of determinant $-1$, so rank at most seven. The moving triple is constant on 12 orbits, all distinct on the other 60. The 60 three-subsets with multiplicity cover each pair 12 times by the OA, and each letter occurs 30 times. Their real incidence matrix has rank six by its Gram matrix; thus there are at least five distinct subsets up to complements. These project to spanning vectors in $E$: any nonzero functional is given by a nonconstant zero-sum vector mod 3, of multiplicity type $(4,1,1),(3,3,0)$ or $(2,2,2)$ up to permuting residues. At most eight three-subsets have zero sum for any such vector, hence at most four complementary pairs. So the kernel $v=0$ has dimension at most three. It contains the 12 constant-triple orbits, again with distinct sign patterns, impossible.

## Reduction to two small permutation groups

If the automorphism group were point-transitive, take a Sylow 3-subgroup $S$. Each of its point orbits has length divisible by 27: the 3-part of a point stabilizer in the full group is exactly $|S|/27$. In what follows assume only this orbit divisibility, so $|S|\ge27$ and the number $r$ of point orbits is at most eight. We just proved that $S$ acts faithfully on positions (a nontrivial kernel would contain an element of order three).

Let the position orbits have lengths $d_i\in\{1,3,9\}$. Above the $i$-th let $s_i$ be the number of orbits on flags, a flag meaning a position and one of its six letters. This equals the number of orbits on letters of a stabilizer of one position, so $s_i\in\{2,4,6\}$. We have

$$
t=\dim V^S=\sum_i(s_i-1),\qquad 0\le36+4r-12t.
$$

Indeed $V^S$ consists of invariant coefficient functions on flags summing to zero on each position, evaluated by summing along each word. The inequality is the trace of $H$ on invariant functions, nonnegative since it is the sum of numbers of neighbors within each orbit, one number per orbit. Thus $t\le5$.

For $s_i=2$ the two flag orbits each select three letters at each position. The sum $B_i$ of the corresponding signs on a word across that position orbit is constant on each word orbit, has mean zero and mean square $d_i$ by the OA. For an orbit of size $216p$, the within-orbit degree satisfies

$$
0\le H_{\rm in}\le 4+36p-12p\sum_{s_i=2} B_i^2/d_i.
$$

This follows by taking the Rayleigh quotient on its indicator since $H=4I+J/6-12P_V$, where $P_V$ is orthogonal projection, and using the orthogonal vectors $B_i\in V$. In particular the sum is at most $17/3$ since $p\ge1/8$.

If there is no orbit of nine positions, $t\le5$ forces five triples all with $s_i=2$. For a triple call $|B_i|=3$ extreme; this occurs on a quarter of all words by the second moment. Two simultaneous extremes would give a sum at least $7>17/3$, impossible, but the mean number is $5/4$. The case $9+3+1+1+1$ likewise forces all split ($s_i=2$); the three singletons preclude even one extreme at the triple. We are left with $9+3+3$. Here the triples must still split: otherwise a distinguished singleton letter at each of the three positions is one flag orbit. Its match count has mean square $3/6+6/36=2/3$, impossible since eight times that mean square is integral by orbit divisibility.

Projection to the nine positions is faithful. Otherwise there is a nonidentity kernel element $g$ of order three, rotating both remaining triples (one alone is excluded). It commutes with $S$ since on the positions the rotations commute. On the fixed nine positions its fixed-letter count is uniform by transitivity. It cannot be six by minimum distance 12. It cannot be three: the random number of fixed letters on these nine has mean $9/2$ and variance $9/4$, whereas values at most three or equal to nine force variance at least $(9/2-3)(9-9/2)$ by the nonnegativity of $(x-3)(x-9)$ on that support. Thus there are none. Each moving triple contributes zero, one or three agreements, and together they must contribute zero or three. Neither can contribute one. In either triple the set where it contributes three is invariant under $S$ and has size 36 by the OA (a specified pair in the cycle agrees after the letter identification precisely on this set). This contradicts orbit divisibility.

Thus $S$ has order 27 or 81, the 3-part of $9!$ being 81. In the latter case its action on nine positions is a Sylow subgroup
$W=C_3^3\rtimes C_3$, with the top group rotating the three base factors. The last nontrivial lower central term is the diagonal $C_3$ (successive commutators with the rotation give first the base vectors of sum zero and then the diagonal). Its generator $z$ acts on all nine positions in three cycles. It fixes the two remaining triples positionwise. It cannot fix all letters throughout either: then every word already agrees in at least three positions with its image, while some word has an additional agreement by the OA along a moving cycle. To see the fixed-word issue here explicitly, if one whole triple has all letters fixed, a word with any further agreement must be fixed. For an edge of a moving cycle, the 36 words agreeing along that edge must therefore all be fixed. Thus $z$ has exactly 36 fixed words (any fixed word must agree on this edge). The center of $W$ acts centrally on the whole array, so this set must have cardinality divisible by 27, impossible.

Consequently on at least one size-nine flag orbit of each remaining triple $z$ acts nontrivially. Each such action is faithful, since any nontrivial normal subgroup of a finite 3-group meets the center nontrivially and here the center has order three. The image is a Sylow subgroup preserving the three blocks of flags above the positions. Its kernel on the three positions is elementary abelian of order 27, because the action embeds it in $S_3^3$. But the only abelian subgroup of order 27 in $W$ is the base: an element outside the base centralizes only the diagonal within the base. Thus the original base fixes both remaining triples pointwise on positions. A single base rotation then moves just one triple, already excluded.

In the order-27 case, $S$ is regular on each of eight word orbits and nonabelian (an abelian transitive faithful action on nine points would have order nine). Its center has order three and the quotient by it is elementary abelian of order nine by the elementary structure of groups of order $p^3$: a cyclic central quotient would imply commutativity. Let $q$ generate a position stabilizer on the nine positions. It is not central by faithfulness, and with an element $p$ independent modulo the center generates $S$. Their commutator generates the center. We may choose $p$ and the central generator $z$ with

$$
qp=pqz,\qquad q^3=z^3=1,\qquad p^3=z^e,\quad e=0\text{ or }1,
$$

by inverting $q,z$ if necessary. Thus every element is uniquely $p^xq^yz^t$ with exponents modulo three, and multiplication adds the coordinates with an extra $yx'+e\lfloor(x+x')/3\rfloor$ in the central coordinate. The stabilizers on the nine positions are the conjugates of $\langle q\rangle$, each occurring at three positions since there are three conjugates. The center therefore rotates three triples in these nine positions, and as above it acts nontrivially on at least one of the two flag orbits on each outside triple.

In fact the stabilizer $\langle q\rangle$ has no fixed letter on its six letters. Write $s(q)=\sum (f_i-1)$ over the positions fixed by $q$, with $f_i$ the number of fixed letters there. This is the trace on $V$. Since $q$ fixes no word, the number of words adjacent in $H$ to their $q$-image is $36-12s(q)$, by the eigenspaces or the projection formula. Each outside triple contributes nonnegatively: if fixed positionwise by $q$, its position stabilizer $D$ has index three, contains $q,z$ and equals $\langle q,z\rangle$. On a flag orbit where $z$ acts nontrivially the three positions have letter actions given by conjugating the action of $D$ on three letters. There $q$ acts as the identity on exactly one of the three fibers, because its three conjugates $qz^j$ give the three powers of the rotation exactly once. Hence at least three letters are fixed in the triple. On the nine-position orbit $q$ fixes three positions with the same fixed-letter count (stabilizer $\langle q\rangle$ at each, and conjugation may only interchange generators). Three or more fixed letters at each would give $s(q)\ge6$, impossible.

We have thus obtained two regular flag orbits above the nine positions. In particular this orbit splits into two signs. On each word $B_9$ is odd; $B_9^2=81$ is impossible by the degree bound. More precisely $H_{\rm in}$ is exactly

$$
4+36/8-\frac{12}{8}\left(B_9^2/9+B_3^2/3+{B'_3}^2/3\right),
$$

because all invariant vectors of $V$ are accounted for. Integrality forces $3\mid B_9$. Hence $|B_9|=3$, i.e. a 6:3 split.

## Final finite check

Here are the enumeration details of `verify.py`. Work within a *single* regular word orbit. A word chooses one flag at each position; for each of the 13 inverse pairs of nonidentity elements choose a representative $g$, and count the chosen flags still chosen after applying $g$. The count is unchanged for $g^{-1}$. Across the three position orbits, these counts must sum componentwise to zero or three.

* On the nine positions the two regular flag sets are copies of $S$, the projection being $s\mapsto s\langle q\rangle$. In coordinates $(x,y,t)$ the position is $(x,t)$ and the letter consists of a sign and $y$. Call the minority sign first; translate the word to put that sign at $(0,0)$. Independent right translations by powers of $q$ in the two flag sets commute with $S$ and preserve all positions. Thus normalize $y=0$ at $(0,0)$ and at the first majority position. Enumerate $\binom{8}{2}3^7=61236$ cases.
* On an outside triple $D$, the index-three position stabilizer, contains the center. Its action on each sign fiber of three letters is transitive with a kernel of size three. The two flag sets are consequently coset spaces $S/K$ projecting to $S/D$, one kernel $K$ per sign. The subgroup $D$ cannot be cyclic of order nine since then the unique order-three subgroup, the center, would be killed on both flag sets. Thus $D=\langle h,z\rangle$ with $h=q,p,pq,pq^2$ for exponent three, only $q$ for exponent nine. (For $e=1$ all elements outside $\langle q,z\rangle$ have order nine.) At most one of the four kernels (two for each outside triple) can be central. Indeed, each central kernel contributes an average $3/2$ fixed-letter matches with $z$ (three positions, half the letters); the nine moving positions contribute on average $9/6$ by the OA, and the total average cannot exceed three because $z$ has no fixed words. So, ordering the two outside triples suitably, enumerate all ordered pairs of noncentral order-three kernels for the first, and all ordered pairs except both central for the second. Enumerate all $6^3$ flag choices. Relative origins of the two sign sets require no extra choice since both may start at arbitrary flags above the same base position.
* For speed, equal count tuples can be merged: keeping track of whether a tuple can arise with both kernels noncentral, the sum of the 13 entries in a small tuple is 12 for an extreme and 6 otherwise. Indeed if $j$ of the three letters have one sign, that sum is $(3(j^2+(3-j)^2)-3)/2$ by transitivity and stabilizer size three. Add two small tuples, discard entries over three, and index the sums by their negatives modulo three. Test each big tuple against the matching index, retaining if each total is at most three. This deliberately does not require the two outside actions to be compatible beyond the conditions used.

The check leaves 162 and 54 big tuples counted with normalized word multiplicities, respectively. It shows that every surviving word orbit has **exactly one** extreme for $e=0$ and **none** for $e=1$. Both contradict the mean number $2/4=1/2$ of extremes per word in the whole array. This proves the orbit and point-transitivity assertions.

## Larger primes

Suppose an automorphism has prime order $p\ge7$. At a fixed position it fixes all six letters. There cannot be two fixed positions: every fiber over them has size six, so would be fixed pointwise, and fixing every word fixes every block. The cycle lengths on 15 positions therefore force $p=7$, with one fixed position and two cycles of length seven. Identify letters along each cycle so that the automorphism acts by cyclic shift.

Every fixed word is constant on each cycle, and two such words have different constants on each cycle since they cannot agree in seven positions. There is at least one fixed word for each letter in the fixed position, since $36\equiv1\pmod 7$. Thus there are six fixed words. Relabel so each is constant throughout.

Fix the letter $i$ at the stationary position. Besides the constant word there are five orbits of length seven. Take one representative from each. Its multiplicity vectors $a,b$ on the two cycles satisfy:

* $a+b$ has entry 2 at $i$, entry 0 at one other letter $j$, and entry 3 elsewhere. Indeed the word has either zero or three agreements with each constant word. The five omitted letters $j$ are different: each letter other than $i$ occurs six times at each moving position among the words under consideration by the OA, hence its total in the five vectors $a+b$ is 12.
* The number of equal-letter pairs within the two cycles combined is six. Each of the six nonidentity shifts has exactly two moving agreements (the stationary one is automatic), counting each unordered pair twice.

A total multiplicity of three contributes one or three such pairs, according as it splits $2+1$ or $3+0$; the total of two contributes zero or one. To make six, exactly one of the four threes must be unsplit and the two must split evenly. Since each cycle has length seven, this gives

$$
a-b=\sigma(4e_t-\mathbf 1+e_i+e_j)
$$

where $t$ is the unsplit letter and $\sigma=\pm1$. Now compare two representatives from distinct orbits. All seven relative shifts have exactly two moving agreements. Thus $a\cdot a'+b\cdot b'=14$. But $(a+b)\cdot(a'+b')=31$, so $(a-b)\cdot(a'-b')=-3$. Modulo four this says $1\equiv3\sigma\sigma'$, since the complements of $\{i,j\}$ and $\{i,j'\}$ overlap in three letters. All five signs would have to be pairwise opposite, a contradiction.

## No transitivity on the 90 blocks either

Here a flag still means one of the 90 **blocks** (a letter with its position), not an incident point-block pair.

We will use two standard results:

* No OA of strength two on 36 words of length four over six letters exists. Indeed its last two entries as functions of the first two would give orthogonal Latin squares of order six (Tarry's theorem; see also [Stinson's proof](https://www.math.uci.edu/~brusso/%5B40%5Dstinson1984.pdf)).
* The primitive permutation groups of degree 15 are $A_6,S_6,A_7,A_8,A_{15},S_{15}$ up to permutation isomorphism; the first two act on two-subsets of six letters. See the [small-degree table of Sambale, Table 3](https://www.iazd.uni-hannover.de/fileadmin/iazd/sambale/teach/gt.pdf#page=107), or the primitive permutation group library (the two-subset actions are primitive, with point stabilizer orbits of sizes 1, 6, 8).

Suppose $G$ is transitive on flags. Its kernel $K$ on the positions has order prime to three, as proved earlier. All $K$-orbits on flags have the same size, dividing six, hence size one or two. In the latter case $K$ is elementary abelian of exponent two. Each nonidentity element acts freely on words: otherwise the number $X$ of moved entries of a random word has mean $0<\mu\le10$ (at each position at least two letters are fixed), variance at most $\mu$ by pairwise independence and second moment at least $12\mu$ by minimum distance. This is impossible. Averaging the agreements of a word with its $K$-translates gives $15/2\le3+12/|K|$, so $|K|=2$. This kernel generator is odd on flags (45 swaps), so the even subgroup maps isomorphically to the position group. This splitting also holds trivially for a trivial kernel by using $G$ itself. Thus we can work with an actual automorphism subgroup $P$ acting faithfully and transitively on positions, with $9\mid |P|$ by flag transitivity.

Here and below, the following observation is useful. An element of order three with four cycles of positions cannot fix all letters at the three stationary positions. Otherwise any further agreement forces a fixed word. Identify the letters along each cycle so that the action is pure rotation. Exactly 36 words agree on a specified pair in one cycle by the OA, so these would be precisely the fixed words. Their four letters on the cycles give the impossible OA above: two distinct fixed words cannot agree in two cycles. Similarly an involution swapping six pairs of positions cannot fix all letters in the three stationary positions: we would obtain 36 fixed words, now on six cycles with agreement in at most one, again impossible.

### Imprimitive reductions

We first exclude an elementary abelian rank-four subgroup $E$ acting by rotations on five triples. On each triple on which it is transitive, the stabilizer of one position has orbits on its six letters of sizes one and three. These can be grouped into two sets of size three; transport them to the other two positions by rotation, giving two invariant sets of nine flags each. The kernel on each such set has order at least nine: an abelian transitive action on a size-nine orbit has image of order nine, and if the stabilizer fixes the three letters individually the image has order three. We only need the case where $E$ is transitive on every triple.

These ten kernels have pairwise trivial intersection. Indeed, suppose a nonidentity element belongs to two. Write $k$ for the number of triples it rotates; $2\le k\le4$. It fixes at least 18 flags, since each kernel fixes nine. Thus the mean agreement with its image is at least $3+k/2$ (each fixed flag contributes $1/6$, as does each moving position by the OA). If $F$ is the fixed word count then

$$
3+k/2\le3+F/18,\qquad F\le36
$$

by the OA on one pair in a moving cycle. Every stationary position must therefore have at least three fixed letters, with the same fixed-letter count throughout a stationary triple by commutation. For $k=2$ this gives mean at least $9/2+1>5$, impossible. For $k=4$ the sole stationary triple has all letters fixed, already excluded. For $k=3$ we need exactly three fixed letters at each of the six stationary positions: any more would give mean at least $9/2+3/2>5$. But then two independent uniform fixed words agree on average in at least $6/3+9/6=7/2$ positions by Cauchy-Schwarz, more than $3+12/F$ since $F\ge27$. This proves disjointness off the identity.

The ten kernels now cover all 80 nonidentity elements, by counting. Yet the rotation vectors form a hyperplane of $\mathbb F_3^5$ containing no vector of weight one. Its defining coefficients are all nonzero, and after rescaling coordinates it contains $(1,1,1,1,-1)$, moving all five triples. This is a contradiction.

If $P$ preserves five triples, let $N$ be its intersection with the group of independent rotations on them. Since $9\mid |P|$ and $9\nmid |S_5|$, this is nontrivial. An element of order five induces a five-cycle on the triples, and by orienting them consistently we may suppose that it permutes the five rotation factors cyclically. The invariant subspaces are zero, the diagonal, the sum-zero hyperplane and the whole space: the order of three modulo five is four, so the nontrivial factor of $X^5-1$ is irreducible over $\mathbb F_3$. Rank five is impossible by the single-cycle exclusion and rank four by the preceding argument. Thus $N$ is diagonal. The induced group on five triples contains $A_5$ since its order is divisible by 15 (a subgroup of $S_5$ of order divisible by 15 intersects $A_5$ in one of order 15, 30 or 60; 15 forces a cyclic group, and 30 is excluded by simplicity). The normalizer of the diagonal rotation consists of the translations on each triple, the common reversal and $S_5$. In the inverse image of $A_5$, take the subgroup with no reversal; it still maps onto $A_5$ by simplicity. Its kernel is $N$. The sum of the translation coordinates is a homomorphism on this subgroup which is nonzero on $N$, so this subgroup is $A_5\times C_3$, acting transitively on the 15 positions. The central $C_3$ rotates each triple.

If $P$ preserves three sets of five, its kernel on these sets projects on each to a subgroup of $S_5$ of order divisible by 15: the kernel order is divisible by 15 and the projections are mutually conjugate up to relabeling. Hence its commutator subgroup projects onto $A_5$ on each factor. A subdirect product of copies of a nonabelian simple group is a product of diagonals on parts of the index set. For clarity, project off the last coordinate: the kernel is normal in the last factor, so either the factor splits off, or this coordinate is given by an epimorphism from the previous product of diagonals, necessarily an isomorphism on one factor and trivial on the others by normality and commutation. Since the three factors are permuted transitively, we get the full product (impossible by the single-cycle exclusion) or one diagonal. After relabeling it is the standard diagonal since all automorphisms of $A_5$ come from $S_5$ (the five Sylow two-subgroups give this faithful permutation representation of the automorphism group by conjugating the faithful inner action). Its normalizer is $S_5\times S_3$ since $A_5$ has trivial centralizer in $S_5$. Thus $P$ contains $A_5\times C_3$: an order-three lift of a three-cycle of sets has even $S_5$ component which can be canceled. This gives the same situation as before, grouping positions into the five orbits of the central $C_3$.

### The subgroup of order 180

Write $L=A_5\times C_3$. In the actions just obtained a position stabilizer maps isomorphically to $A_4$ (the stabilizer of one of five triples), hence is the graph of a homomorphism $A_4\to C_3$. Up to inversion of the central generator this homomorphism is trivial or the natural quotient by the Klein four group.

The subgroup $L$ is normal in $P$: in the five-triple reduction it is the no-reversal inverse image of $A_5$, and in the three-set reduction it is normal even in $S_5\times S_3$. Thus it is normal in $G=KP$ since $K$ centralizes $P$ (being trivial or normal of order two). Its orbits on flags therefore have equal size. As $L$ is transitive on positions, the position stabilizer's orbits on the six letters all have equal size too.

The stabilizer actually acts transitively on the six letters. Indeed, an order-three element of the stabilizer fixes three or six positions (on each preserved triple it commutes with the central rotation). It cannot act trivially on the six letters: for each other fixed position it would again act trivially since all subgroups of order three in a position stabilizer are conjugate there. This is impossible by minimum distance or the preceding four-cycle observation. Consequently the stabilizer orbits have equal size divisible by three. Two orbits of size three would make each Klein involution fix all six letters, since every action of $A_4$ on three letters kills the Klein four group. Such an involution fixes exactly three positions and swaps six pairs, so this is excluded by the involution observation. Thus the six-letter action is on cosets of an order-two subgroup; in particular each involution fixes two letters at each of its stationary positions.

For an involution $v$ of this type, let $B$ be the number of fixed letters used in the three stationary positions, and $J$ the number of moving pairs where the letters match under the identification given by $v$. Then $B+2J$ is 0, 3 or 15, the last precisely for fixed words. Thus $B$ is 0, 1 or 3. By the OA its first two factorial moments are $1,2/3$, so $\Pr(B=1)=2/3$. But $\mathbb E J=1$, and $J$ is one when $B=1$, six for fixed words and zero otherwise. Hence **12 words** are fixed.

The finite check below finds at most **four** candidates in each of the two actions, excluding this case.

### Primitive case

By the degree-15 list and the prime restriction it suffices to exclude $A_6$ acting on two-subsets. A position stabilizer is $S_4$ acting on the remaining four indices, with parity determining the permutation of the first two. A single three-cycle fixes three positions, and cannot fix all letters there. As before the position stabilizer has orbits on the letters all of the same size, since $A_6$ is normal in $P$ and hence in $G$. Thus the action has one six-orbit or two three-orbits.

A double transposition of $A_6$ fixes three positions. At two of these (the swapped pairs) it acts via a transposition of the stabilizer $S_4$, at the third via a double transposition. Write $t,u$ for the respective numbers of fixed letters. If $B$ again counts matches at these stationary positions, $B=2$ is impossible. In particular if exactly two of $t,t,u$ are positive this contradicts pairwise independence. Also, if two are six the third must be six, already excluded.

With two three-orbits, the two actions are on cosets of Sylow two-subgroups, giving $(t,u)=(2,6)$. Then $B=2$ occurs by independence of the first two positions, a contradiction. For a six-orbit the stabilizer has order four: cyclic, normal Klein four, or Klein four generated by disjoint transpositions. These give $(0,2),(0,6),(2,2)$ by counting conjugates. For $(0,2)$ there are no fixed words and $\mathbb E J=1/3$, impossible.

For $(2,2)$ each involution fixes 12 words as above. Write $f$ for the fixed count for a double three-cycle and $b$ for a five-cycle. Then $b=1$ or 6: it is 1 modulo five and fixed words are constant along each moving cycle after relabeling, hence at most six. All order-five subgroups are conjugate. A single three-cycle fixes no words because the six-letter action has stabilizer of order four. An element of order four could also fix words; write $d$ for this count. By Burnside's lemma

$$
360\mid 216+45\cdot12+40f+90d+144b .
$$

We now determine $d$. An element of order four acts as a four-cycle times a transposition on the six indices, so fixes one position, the transposed pair. Its action there is via a four-cycle of $S_4$. In the case $(2,2)$ a four-cycle fixes no letter since the letter stabilizer is generated by disjoint transpositions. Thus $d=0$, and the displayed sum is 20 modulo 40, impossible.

This leaves $(0,6)$, the six-orbit with stabilizer the normal Klein four. The finite check finds no possible word fixed by a five-cycle, impossible since $216$ is not divisible by five.

### Details of the two finite tests

In the routine `checks`, flags are the left cosets of a subgroup $F$ of the position stabilizer $D$ inside the group under test. Positions are the cosets of $D$; a word is a section of this projection. For $A_5\times C_3$, use indices 0 through 4 with $A_4$ fixing 0; the quotient map uses the cyclic permutation of the three matchings of the other four indices. The subgroup $F$ is generated by $(1\,2)(3\,4)$ with trivial central coordinate; all choices are conjugate within $D$. Take this same involution for $v$. For $A_6$ take $D$ stabilizing the pair $0,1$, $F$ the Klein four on the remaining indices, and $v=(0\,1\,2\,3\,4)$.

For each position cycle of $v$, choose any flag above its first position having exactly that cycle length; its translates then fill that cycle. This lists each fixed section exactly once: $2^3 6^6=373248$ sections for each order-180 test, $6^3=216$ for the $A_6$ test. Keep only sections meeting every group translate in 0, 3 or 15 flags. The check is necessary even when different group elements yield identical words. The resulting counts 4, 4 and 0 give the contradictions above and complete the block-transitivity proof.
