# A smaller four-clique multiplicity on the same Abelian group

Even-Zohar and Feinstein, [Improved Constructions for Ramsey Multiplicities](https://arxiv.org/abs/2612.16697v1), §8, suggest that their $W_{3072}$ is optimal among weighted Cayley graphs on Abelian groups. **It is not optimal even on its own group.** In fact, for the two weighted Cayley graphs below,

$$
\begin{aligned}
c_4(V_4)&=\frac{679433162988741019}{22543424343244800000}<0.030138863,\\
c_4(V_5)&=\frac{7863804753128183}{260919263232000000}<0.030138844,\\
c_4(W_{3072}(\gamma,\delta))&>0.030138877991\qquad (0\le\gamma,\delta\le1).
\end{aligned}
$$

The first graph uses the same group of order 3072 and the second one has order 6144. These examples go beyond the single-hyperplane splits in the paper. They do not challenge the enumeration of those splits. This is a result about the proposed **Abelian** optimum, not a record for the unrestricted problem: e.g. the Iqbal candidate on the [optimization problems 89a page](https://teorth.github.io/optimizationproblems/constants/89a.html) gives about $0.030138835536$ without the Abelian requirement.

## Construction

Write a vertex as $(x,s,t)$ in

$$
G_d=\mathbb F_2^6\times\mathbb Z/3\times\mathbb F_2^d,\qquad d\in\{4,5\}.
$$

Use bit masks for binary vectors, with addition denoted by $\oplus$ and dot products taken modulo two. In the following rule $(x,s,t)$ denotes a **difference** of vertices. Start with the red probability given by the exclusive-or of four indicators: $s\ne0$, and each of the three consecutive pairs of bits of $x$ being 11. This is the tensor base in the paper. Change only the differences with $s=0$ and

$$
x\in\{z_i,\bar z_i:1\le i\le6\}\cup\{w\},\quad
(z_1,\ldots,z_6)=(13,14,7,11,19,35),\quad w=63,\quad \bar z_i=z_i\oplus w.
$$

These are the special differences in the source's appendix encoding. We specify the new **blue** probabilities by giving their numerators with denominator 120. Negation preserves the rule, so this is a symmetric weighted Cayley graph.

Use the following lists of masks $L_i$ and targets $b_i$, in order:

| $d$ | $L_1,\ldots,L_6$ | $b_1,\ldots,b_6$ |
|---|---|---|
| 4 | (1,2), (4,8), (7,10), (5,11), (9), (6) | 0,0,1,2,0,0 |
| 5 | (1,2), (4,8), (9,22), (5,25), (7,19), (11) | 0,0,1,0,1,1 |

Let $r_i$ be the length of $L_i$ and $l_i(t)$ the integer whose bits, **least significant first**, are the dot products of $t$ with its masks. At $z_i$ use $53r_i$ if $l_i(t)=0$, and zero otherwise. At $\bar z_i$ use $53r_i$ if $l_i(t)=b_i$, and zero otherwise.

For $d=4$, put $m(t)=\sum_{i:l_i(t)=b_i}r_i$. At $w$ use 120 if $m(t)\ge5$, 29 if $m(t)=2$, and zero otherwise.

For $d=5$, use this table for $w$ and **replace** the fourth pair of rows as indicated. Entries not specified in these three rows are zero.

| $x$ | $t$ giving 120 | remaining nonzero entries |
|---|---|---|
| $z_4$ | 2,15,21,24 | 46 on 0,7,10,13,16,23,26,29 |
| $\bar z_4$ | 0,13,23,26 | 46 on 2,5,8,15,18,21,24,31 |
| $w$ | 0,1,2,7,8,12,15,16,17,18,21,24,26,28 | 54 on 4,19 |

**Idea.** A hyperplane split uses one nonconstant binary character. A codimension-two coset uses three, since its indicator is the product of two affine hyperplane indicators. The spaces spanned by the six lists in each row of the first table intersect pairwise only at zero. Thus, before the extra replacements, different directions have disjoint nonconstant Fourier supports. This avoids interference when averaging products of centered rows around squares: the four frequencies must coincide by orthogonality at each vertex. Meanwhile the convolution of the two blue rows in a pair is supported precisely on the translated coset $l_i=b_i$. Hence a large value of $m$ identifies where to concentrate blue weight at $w$ to correlate with many pairs at once. The $d=5$ replacements refine this starting rule. The count below uses all six edges, not just triangles and squares.

## Exact count

For a red probability function $p$ on $G$, the weighted multiplicity is

$$
\frac1{|G|^3}\sum_{a,b,c\in G}
\left(\prod_{v\in D}p(v)+\prod_{v\in D}(1-p(v))\right),
\quad D=(a,b,c,a-b,a-c,b-c),
$$

where products use all six positions, **including repetitions**. Indeed in the source's balanced random blow-up of size $m|G|$, four distinct uniformly sampled vertices have asymptotically independent uniform block labels: sampling with replacement differs by at most the probability of a repeated vertex, bounded by $6/(m|G|)$. Even if two labels coincide, the edges on the four distinct vertices are independent conditional on the labels. Translate the first label to zero for the displayed formula. For each size some coloring has density at most its expectation, so the limit also gives $c_4\le c_4(V_d)$.

Here is a short exact enumeration algorithm, implemented in [verify.py](verify.py). First enumerate the $192^3$ ordered triples of base labels. Encode $(x,s)$ by $x+64s$ for representatives $s=0,1,2$. On taking the bitwise exclusive-or of two such labels, the upper field need only distinguish zero from nonzero, so this operation gives the correct row even though it does not compute subtraction modulo three. Record the six edge types in the order $01,02,03,12,13,23$: one of the thirteen special rows or a fixed color. Drop tuples containing both fixed colors. Combine equal type lists up to relabeling the four vertices, retaining multiplicities. This is exact because a permutation of the four auxiliary labels followed by subtracting the new first label is a bijection on rooted auxiliary triples, and every edge row is symmetric.

For each resulting list, loop over the $2^{3d}$ auxiliary triples. Look up the six blue numerators $u_j$ at their auxiliary differences and add the multiplicity times

$$
\prod_{j=1}^6 u_j + \prod_{j=1}^6(120-u_j).
$$

The integer totals in increasing order of $d$ are

$$
2609023345876765512960,\qquad 20872173486190848344064.
$$

Dividing by $120^6(192\cdot 2^d)^3$ gives the asserted fractions.

## Uniform comparison, without rounded optimizers

For the paper's Proposition 22 take $d=4$. For each pair the red weight is $\gamma$ on dot product zero and 1 elsewhere, using the single masks $1,2,3,4,8,12$ respectively. At $w$ the red weight is $\delta$ if both bit pairs of $t$ are nonzero and 0 otherwise. Running the same count symbolically gives the polynomial $P=3072^3 c_4(W_{3072})$ in that proposition. Specifically, if a tuple has $i$ occurrences of $\gamma$ and $j$ of $\delta$, add $\gamma^i\delta^j$ if there is no fixed zero, and $(1-\gamma)^i(1-\delta)^j$ if there is no fixed one, each with the tuple multiplicity.

In each pure second derivative keep the constant and replace every remaining monomial by 1 for a negative coefficient and 0 otherwise. For the mixed derivative sum absolute coefficients. This gives on the unit square

$$
P_{\gamma\gamma}\ge103979520,\qquad P_{\delta\delta}\ge1936224,\qquad
|P_{\gamma\delta}|\le9780480.
$$

The product of the first two bounds exceeds the square of the third, so $P$ is convex. Its tangent plane at $u=(558335920,953111123)/10^9$ gives

$$
P(\gamma,\delta)\ge P(u)-|P_\gamma(u)|-|P_\delta(u)| > 3072^3\frac{30138877991}{10^{12}}.
$$

The last comparison uses exact fractions. Run `python3 verify.py` to reproduce the enumeration, Hessian bounds and comparison. A negative control transfers one numerator unit between two entries of a row and checks that the exact density test rejects the change.

## Independent Lean verification

The theorem [`RamseyTensor.counterexamples`](../../lean/Conjectures/RamseyMultiplicityTensor.lean) starts from independent edge colours on unordered pairs of blow-up vertices. It counts ordered quadruples of distinct vertices in both numerator and denominator, so the factors of $4!$ cancel. The proof of the limit then allows repeated **block labels**.

Rather than importing the Python counts, Lean expands the edge sign $\chi=1-2p$. Let $M,T,C,H$ be the average products of signs on one edge, a triangle, a four-cycle and a four-clique, respectively, with uniform independent labels. Adding the two colours eliminates odd terms. Translation invariance makes the average sign on a pendant edge equal to $M$, giving

$$
32c_4(p) = 1 + 15M^2 + 12MT + 3C + H.
$$

The quadratic sign $q$ of the three binary pairs satisfies

$$
q(x)q(y)q(z)q(x+y)q(x+z)q(y+z)=q(x+y+z).
$$

This identity and the vanishing autocorrelation of $q$ at nonzero six-bit shifts reduce the expansion around the tensor base to sums over special rows.

For the polynomial check, Lean evaluates nonnegative sums in $1-\gamma,1-\delta$ at $B,B^7$ with $B=2^{40}$. A monomial with exponents $i,j$ contributes to digit $i+7j$; degree at most six separates the digits, and evaluation at $1,1$ bounds every coefficient below $B$. The resulting identity holds for all real parameters. On the unit square the proof bounds the Taylor remainder at the same rational point as above by a nonnegative quadratic form.
