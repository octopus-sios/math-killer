# A regular induced six in every 47-vertex graph

**Theorem.** Every finite simple graph on 47 vertices has six vertices inducing a regular graph. In particular $N_6\le 47$.

This concerns **exactly six**, not a regular subgraph on six or more vertices. [Dyson, arXiv:2612.14762v1, §§1, 13](https://arxiv.org/abs/2612.14762v1) reports $28\le N_6\le 52$. We improve the upper bound without using the earlier computer searches. We do not determine the threshold or settle whether $\mathcal R_{\ge 6}(21)$ is empty.

## The certificate

We adapt the finite sum-of-squares method of [Freitas Ramos, Barros Hulak and de Queiroz, §3](https://hexagonmath.org/pdf/2612.00338v2). Their order-six bound concerns **at least** six. Our certificate is for a different list of allowed windows: even regular seven- and eight-vertex graphs must be included if they contain no regular six. Only squares and their complements are used; no auxiliary restrictions on neighborhoods are needed.

Write $N=47$. A *window* is an induced graph $W$ on eight vertices. A test has a root size $k$ and tail size $\ell$ with $(k,\ell)=(2,3)$ or $(4,2)$. It assigns an integer $f(R,P)$ to an induced graph on disjoint sets $R,P$ of sizes $k,\ell$, invariant under permutations within each set. In a window put

$$
 a_f(W) = \sum_R\ \sum_{P,Q}
 \frac{D}{\binom{N-8+j}{j}} f(R,P) f(R,Q),
 \qquad j=|P\cap Q|.
$$

Here $R$ runs over the $k$-subsets, and $(P,Q)$ over **ordered** pairs of $\ell$-subsets outside $R$, including equal pairs. The common multiplier $D=11480$ is the least common multiple of the denominators for $0\le j\le 3$.

In any $N$-vertex graph $G$, summing over all windows gives

$$
 \sum_{|U|=8} a_f(G[U])
 = D \sum_R \left(\sum_P f(R,P)\right)^2 \ge 0,
$$

where on the right the subsets range over the whole graph. Indeed each triple $(R,P,Q)$ occupies $8-j$ vertices and thus lies in exactly $\binom{N-8+j}{j}$ windows.

Let $a$ be the sum of the 144 window scores $a_f$ specified by the certificate, and put $s(W)=a(W)+a(\overline W)$. The preceding nonnegativity holds also for $s$ by applying it to $G$ and its complement. But the exact check below gives

$$
 \max\{s(W): W\text{ has no regular induced six}\} = -13011715314 < 0.
$$

If $G$ contained no regular induced six, every window would satisfy this strict inequality, a contradiction.

## Reproducing the finite check

Run `python3 verify.py` in this directory (Python 3.10+, standard library only). The proof data are integer coefficients; no optimizer or rounding is used in verification.

* **Coverage.** Starting with the empty graph, add a vertex in all ways at each step. For each old five-set, a regular six of degree $d$ through the new vertex is possible exactly when all five old degrees within the set are $d$ or $d-1$, with exactly $d$ vertices of degree $d-1$, and the new vertex joins precisely those latter vertices within the set. The checker excludes exactly these traces for $0\le d\le 5$. Induction by deleting any vertex gives completeness. Deduplication takes the minimum adjacency code among orders sorted by degree, trying all ties. Through order eight the nonempty levels have sizes $1,2,4,11,34,148,964,10472$. Complementation preserves the property (degree $d$ becomes $5-d$ on a six-set) and preserves $s$, leaving 5,240 windows to check.
* **Encoding.** Read the lower triangle row by row, omitting the diagonal, as a binary integer with the first bit most significant. In `data/forms.json`, each block has root size `root`, pattern codes `flags` (root first), and rows `forms` giving the coefficients in that flag order. Each row is one test; unspecified patterns have value zero. The checker expands each code under all permutations preserving the two parts, rejecting overlaps. Thus every value is independent of the chosen order.
* **Scoring.** The checker takes dot products of columns to sum products across tests. It uses both tail orders for distinct tails and only one for equal tails. It checks strict negativity on each representative, then corrupts the data by adding a large single-pattern form and checks that this fails the same inequality.

**How the certificate was found.** We searched for a sum of Gram matrices, one per root type, constrained to give negative scores on all allowed windows. We alternated projections using Douglas–Rachford splitting: one projection to positive semidefinite matrices and nonnegative slack variables, the other to the affine equations for the window scores with slack. Factoring the matrices and rounding the scaled factors produced the integer tests. Only the displayed identity and the integer checks matter for validity.

## Lean verification of the bound

[DysonSix.regular_induced_six](../../lean/Conjectures/DysonSix.lean) proves the stated existence theorem for an arbitrary finite vertex type of cardinality 47. The Lean proof uses a second integer certificate for the **same upper bound**, with only four-root tests. It verifies the bound independently of the Python data and numerical maximum.

* [Incidence](../../lean/Conjectures/DysonSix/Incidence.lean) and [Graphs](../../lean/Conjectures/DysonSix/Graphs.lean) give the global reduction above with all weights divided by seven. The weights for disjoint, overlapping and identical tails are respectively $1640,41,2$.
* [Coverage](../../lean/Conjectures/DysonSix/Coverage.lean) verifies that every graph on eight vertices with no regular induced six occurs up to relabelling and complement among [5,240 entries](../../lean/Conjectures/DysonSix/WindowTables.lean). [The checker](../../lean/Conjectures/DysonSix/Search.lean) starts at order zero. For each one-vertex extension it checks a map to a table entry or a witness to an induced regular six. At the final step it suffices to add back a vertex minimizing $\min(d,7-d)$, with $d$ its degree. This rule is preserved by complementation; ties need no special treatment.
* [Evaluate](../../lean/Conjectures/DysonSix/Evaluate.lean) contains the integer vectors and the schedule of four-subsets. [Symmetries](../../lean/Conjectures/DysonSix/Symmetries.lean) and [Labels](../../lean/Conjectures/DysonSix/Labels.lean) check the index table under transpositions and the expanded coordinates under complementation. Complementation acts by a coordinate permutation depending only on the root graph. The score therefore already includes both orientations.
* [Packed](../../lean/Conjectures/DysonSix/Packed.lean) and [Codec](../../lean/Conjectures/DysonSix/Codec.lean) justify extracting a dot product from the central digit of a product of base $2^{72}$ signed palindromes. [Bridge](../../lean/Conjectures/DysonSix/Bridge.lean) verifies the schedule and relates the packed integer calculation to the weighted sum, and [Checks](../../lean/Conjectures/DysonSix/Checks.lean) proves the strict sign test on every entry by kernel reduction.

In particular, if $x_i$ are the six packed tail values for one root, its contribution is

$$
41\left(\sum_i x_i\right)^2 + 1599\sum_{\{i,j\}\text{ opposite}}(x_i+x_j)^2 - 1638\sum_i x_i^2,
$$

where opposite tails are disjoint.

From the Lean project directory build and replay the subtree with `lake build Conjectures.DysonSix` and `lake env leanchecker Conjectures.DysonSix`.
