> **Extension (2026-12-12, full odd cyclic case in Lean 4):** This result has been extended to **every subset of size $n > 2$ in every odd cyclic group $\mathbb{Z}/m\mathbb{Z}$** (arbitrary even and odd sizes, composite or prime $m$, plus injective projections from arbitrary odd-order abelian groups): see [**PROOF_ODD_CYCLIC.md**](PROOF_ODD_CYCLIC.md) (`SunOddCyclic.odd_cyclic` in [`SunOddCyclicComposite.lean`](../../lean/Conjectures/SunOddCyclicComposite.lean)) and the prime-order foundation [**PROOF_PRIME_EVEN.md**](PROOF_PRIME_EVEN.md) (`SunEvenPrime.prime_cyclic` in [`SunEvenPrimeCycles.lean`](../../lean/Conjectures/SunEvenPrimeCycles.lean)). Prior work includes Ali Raza Jatoi ([Zenodo 24961329](https://zenodo.org/records/24961329), sizes $3\text{–}8$ and large-prime-factor regime for all odd abelian groups) and Müyesser–Pokrovskiy (Theorem 6.9, near-full specialization).

# Distinct cyclic adjacent sums via a cyclic projection

**Partial solution of [Kourovka Notebook 21.130](https://arxiv.org/abs/1401.0300v51) (Z.-W. Sun).**
See [SOURCE.tex](SOURCE.tex) and also [Sun, Conjecture 3.3(i)](https://arxiv.org/pdf/1309.1679#page=9).
For a subset $A$ of a finite abelian group $G$ of odd order, with $n=|A|>2$, we want a cyclic listing of $A$ in which all $n$ sums of neighboring entries are different. This includes the edge from the last entry back to the first.

**Results.** Let $f:G\to\mathbb Z/m\mathbb Z$ be a homomorphism, $m>0$. It need not be onto.

* If $n$ is odd, it suffices that each fiber of $f$ on $A$ have size at most two. In particular, **every odd-size subset of a cyclic group** works. There is also a version with unbounded fiber sizes below.
* For $n=2r$, suppose $f$ separates the elements of $A$. List them as $a_0,\ldots,a_{2r-1}$ in circular order of their images, choosing the cut freely. It suffices that
  $$a_{i+1}-a_i\ne a_{r+i+1}-a_{r+i}\qquad(0\le i<r-1).$$
  The differences are compared in $G$. Of the $r$ pairs of opposite circular gaps, one pair may be left unchecked by cutting there.

* For even $n$ in a **prime cyclic group**, any two distinct members of $A$ can be the endpoints of a spanning path with all adjacent sums distinct. Consequently, a single uniquely represented sum of two distinct elements (up to order, ignoring doubles) suffices for a cycle.

These are sufficient conditions, not a resolution for all sets. For example, in the natural order of six consecutive residues in a large cyclic group, no cut satisfies the gap condition.

## Relation to previous results

[Sun's Remark 3.3](https://arxiv.org/pdf/1309.1679#page=9) notes the torsion-free case. In the finite setting, the results on harmonious and $R$-harmonious groups of [Beals, Gallian, Headley and Jungreis](https://doi.org/10.1016/0097-3165(91)90034-E) cover the whole odd-order abelian group and, by translation, the group with one element deleted (always with $n>2$). For large groups there are also powerful results with very few vertices missing, e.g. [Müyesser and Pokrovskiy, Theorem 6.9](https://doi.org/10.1007/s00222-025-01328-x) on paths with prescribed colors and endpoints. Our projection criteria have no lower bound on density.

[Mosahab (SSRN 7166164), Theorem 1.1 and Proposition 3.2](https://www.researchgate.net/publication/411156166_A_Classification_of_Cyclic_Orderings_with_Distinct_Adjacent_Sums) classifies **initial intervals** in cyclic groups, including the even case. We use exactly that odd index order up to rotation. The point here is why it works for arbitrary spacings and how to order ties when several vertices project to the same point.

## An interval for the sums

Write $t(x)$ for the representative in $[0,m)$ of $f(x)$ plus a fixed shift, reduced modulo $m$. Equal sums in $G$ give congruent sums of keys $t$. If each edge has one key at most $b$ and the other at least $b$, its sum of keys lies in $[b,b+m)$. Thus **equality in the group forces ordinary integer equality of the key sums**. We use this even when the keys wrap around the circle and even when some coincide.

## Odd size: ordering ties

More generally, suppose there is a set $P\subseteq G$ disjoint from $-P$ such that within each fiber on $A$ the rule

$$x\prec y\quad\Longleftrightarrow\quad y-x\in P$$

is a strict total order. For fibers of size at most two, take one element of each pair $\{d,-d\}$ of nonzero group elements. They really are pairs by odd order, and any orientation of a two-element set is transitive. If the keys are distinct, take $P=\varnothing$, so the order of $G$ need not be odd in this case.

Let $n=2r+1$. Sort $A$ by nondecreasing key, breaking ties by $\prec$. Use the following cycle (the repeated start indicates closure):

$$a_r,\ a_0,\ a_{r+1},\ a_1,\ a_{r+2},\ \ldots,\ a_{r-1},\ a_{2r},\ a_r.$$

The low indices run from $0$ to $r-1$, the high ones from $r$ to $2r$, each once before closure. The pairs of indices in the sums, written low first, form a staircase

$$(0,r),\ (0,r+1),\ (1,r+1),\ (1,r+2),\ \ldots,\ (r,2r).$$

Use $b=t(a_r)$. If two sums were equal, the sums of keys would be equal. Neither coordinate's key decreases, so both keys would have to remain unchanged. If just one index advances, cancellation contradicts distinctness of the entries. If both advance, each of the two new entries minus its old entry belongs to $P$. They cannot sum to zero. This proves the odd case.

**Large fibers.** Suppose a second homomorphism $g:G\to\mathbb Z/k\mathbb Z$ together with $f$ separates $A$. Allow an independent shift in the second coordinate for each first-coordinate fiber. If after these shifts all second keys are in $[0,k/2)$, take as $P$ the elements whose unshifted $g$-representative is strictly between $0$ and $k/2$. This is asymmetric; within each fiber it orders by increasing shifted second key, since the shifts cancel in differences. For example, in a product of two cyclic groups, every odd-size set with each row contained in a freely positioned arc of length less than half the second circumference qualifies.

## Even size: two crossing paths

Put $X_i=a_i$, $Y_i=a_{r+i}$ for $0\le i<r$. Start at $X_0$ and move one column right at every step, alternating rows. At the last column go to the other row, then return one column at a time, alternating again. Finally join $Y_0$ to $X_0$. This visits the other vertex of each column on the return trip. Its edges are the two end rungs and both diagonals between each pair of successive columns.

In fact all sums $X_i+Y_j$ with $|i-j|\le1$ are distinct. Use $b=t(Y_0)$ and the interval argument. Two distinct positions comparable coordinatewise have strictly ordered key sums. Incomparable positions in this band can only be $(i,i+1)$ and $(i+1,i)$. Equality there would give $X_{i+1}-X_i=Y_{i+1}-Y_i$, exactly what the gap condition excludes.

This criterion can apply even when **every** sum has multiple representations. For instance let $r\ge 6$ and $3r\le m\le 4r-5$ with $m$ odd. In $\mathbb Z/m\mathbb Z$ use

$$A=\{0,1,\ldots,r-1\}\cup\{r,r+2,\ldots,3r-2\}.$$

The two rows have successive gaps one and two. Yet for every $s$, the sets $A$ and $s-A$ overlap in at least $4r-m\ge 5$ elements. At most one is fixed by $z\mapsto s-z$, leaving at least two distinct unordered pairs summing to $s$.

## Even size: prescribing the ends of a path

Suppose the keys are distinct. Sort as in the even case above, but now no gap condition is needed. Take the path

$$X_0,Y_0,X_1,Y_1,\ldots,X_{r-1},Y_{r-1}.$$

Its sums correspond to $(0,0),(1,0),(1,1),(2,1),\ldots,(r-1,r-1)$ in the cross-sum matrix. The key sums strictly increase, and all lie in the same interval of length $m$ with its right endpoint excluded. Thus this path has distinct sums. Its endpoints are the two extremes in the chosen cut.

In particular, given $x,y\in A$ with $f(x)-f(y)=1$ in a nontrivial cyclic target, shift by $-f(x)$. The keys of $x,y$ are $0,m-1$, so those are the endpoints. For $A\subseteq\mathbb Z/p\mathbb Z$ with $p$ prime and $x\ne y$, take

$$f(z)=(x-y)^{-1}z.$$

This works for **any** two prescribed distinct endpoints, including for sparse sets. The same argument applies modulo a composite number when $x-y$ is a unit.

If $\{x,y\}$ is the unique unordered pair of **distinct** elements of $A$ summing to $x+y$, the path closes: none of its edges joins the endpoints since $n>2$. A representation $2z=x+y$ is harmless. Hence in prime order a counterexample to Sun would have even size and every sum of two distinct members would have at least two such unordered representations.

## Formalization

[Lean 4 source](../../lean/Conjectures/SunCyclicSums.lean), namespace `SunCyclicSums`. The conclusion `HasCycle` uses a bijection on indices $0,\ldots,n-1$, a copy of the first vertex at index $n$, and injectivity of the sums on all $n$ indices. The main statements are `odd_of_at_most_two`, `cyclic_odd`, `odd_of_orientation`, `odd_of_short_fibers` and `even_of_unequal_gaps`. For paths and their closure see `even_path_sorted`, `even_path_of_unit_step`, `prime_even_path`, `HasPath.close` and `prime_even_of_unique`.
