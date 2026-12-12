# Two noncentral gaps in the black spectrum

Hao, Luo and Máčajová ask in [Conjecture 4.1](https://arxiv.org/abs/2612.10042v1)
whether the black spectrum of a connected cubic graph is an interval of
integers with at most its midpoint deleted. **No:** there is a connected
cubic graph on 36 vertices with black spectrum $\{16,18,20\}$.

In fact, for every integer $m\ge 2$ we construct a connected simple cubic
graph $G_m$ on $18m$ vertices, with a perfect matching, such that

$$
\mathcal S_B(G_m)=
\{8m,8m+1,\ldots,10m\}\setminus\{8m+1,10m-1\}.
$$

Thus the two holes are each at distance $m-1$ from the midpoint. The
midpoint $9m$ itself is attained, so these graphs do **not** refute the
separate implication in Conjecture 4.1 about graphs missing the midpoint.
The gaps between consecutive attainable sizes are at most two, as required
by the authors' Theorem 2.1.

## Construction

Take $2m$ core vertices $v_i$ in cyclic order, with indices modulo $2m$.
Join each antipodal pair $v_i,v_{i+m}$ once. Replace each cycle edge by a
path $v_i s_i v_{i+1}$. At each $s_i$ attach a separate copy of the
following seven-vertex graph by one edge $s_i r_i$:

* Start with $K_{3,3}$ on parts $\{a,a_1,a_2\}$ and $\{b,b_1,b_2\}$.
* Subdivide $ab$ with the new vertex $r_i$.

Every vertex now has degree three. The graph is simple and connected, and
has $2m$ cores plus eight other vertices per cycle edge. The antipodal
edges, all bridges $s_i r_i$, and the three edges $ab_1,a_1b,a_2b_2$ in
each copy form a perfect matching.

## Proof of the spectrum

A black-white colouring is valid when every monochromatic component has
at most two vertices, equivalently when each vertex has at most one
neighbour of its own colour. The spectrum records the numbers of black
vertices in **all** valid colourings, without imposing balance.

**Each group of eight contributes exactly four black vertices.** In
$K_{3,3}-ab$, both $a_1$ and $a_2$ see the same three vertices, so both
must oppose the majority colour of those three. Likewise $b_1,b_2$ have
the same colour, opposite to that of $a_1,a_2$. Now $a$ must oppose
$b_1,b_2$ and $b$ must oppose $a_1,a_2$. This gives three black vertices
and unlike colours at $a,b$. This is the $k=0$ case of
[Esperet, Mazzuoccolo and Tarsi, Lemma 7](https://doi.org/10.1002/jgt.22118).
Whichever colour $r_i$ takes, it already agrees with one of $a,b$.
Consequently $s_i$ and $r_i$ must differ.

It follows that the black count is $8m+k$, where $k$ is the number of
black cores.

**One black core is impossible.** Suppose only $v_i$ is black among
cores. Both $v_{i-1}$ and $v_{i+1}$ are white and have white antipodes
because $m\ge2$. Each therefore forces both its incident cycle
subdividers to be black. In particular $s_{i-1}$ and $s_i$ are both
black, violating validity at $v_i$. Swapping colours excludes $2m-1$
black cores as well.

**Every other count occurs.** For $0\le k\le m$ with $k\ne1$, colour the
first $k$ consecutive cores black and the rest white. Make $s_i$ white
if **both** its incident cores are black, and black otherwise. Make $r_i$
opposite to $s_i$, and colour the two original parts of each $K_{3,3}$
black and white respectively.

* A white core has two black subdividers as neighbours.
* Each black core has a white antipode and at least one black cyclic
  neighbour in the block, hence at least one white subdivider.
* Each subdivider opposes its root and at least one incident core.
  The root agrees with exactly one of $a,b$, and the six original vertices
  agree with none of their neighbours except possibly the root.

This is valid. Colour reversal realizes the remaining counts and proves
the formula.

## Verification

The [Lean proof](../../lean/Conjectures/CubicTwoQuasiBisection.lean)
defines validity via reachability along monochromatic edges. In namespace
`CubicTwoQuasiBisection`, `spectrum_iff` gives the full formula,
`counterexamples` proves the graph properties and failure of the interval
assertion for every $m\ge2$, and `example36` specializes to $m=2$.

For an independent check, run
`python3 results/cubic-two-quasi-bisection/verify.py` from the repository
root. It exhausts the 36-vertex colourings, pruning only when a
monochromatic two-edge path is already present. The counts at sizes
$16,18,20$ are $16,256,16$, respectively. As a negative control, switching
the two antipodal edges to pair cyclic neighbours preserves simplicity,
connectivity and cubicity but restores both missing sizes.
