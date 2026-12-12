# Twelve Hamilton cycles at treewidth four

**Theorem.** Let $G$ be a finite simple $4$-regular graph of treewidth at most four. For each edge $e$, the number of Hamilton cycles using $e$ and the number avoiding $e$ are **each either zero or at least six**. In particular, if $G$ is Hamiltonian, it has **at least twelve** Hamilton cycles. Both constants are sharp, already on $K_5$.

Cycles are counted as edge sets, without a starting vertex or orientation. The proof is computer-assisted: it closes a finite system of boundary tables. Its bound does not depend on the number of vertices. It is not an order record or a claim about unrestricted treewidth.

## Why two terminals suffice

Write $e=uv$. Root a width-four tree decomposition at a bag containing $u,v$, and finish with the bag $\{u,v\}$ by forgetting its other vertices. Defer an edge until the first of its endpoints is forgotten. At the last bag the graph constructed is $G-e$: the two terminals have degree three and all other vertices have degree four. A Hamilton path with ends $u,v$ counts a cycle using $e$; a Hamilton cycle in the fragment counts one avoiding $e$. We will exclude multiplicities one through five in this two-terminal fragment.

If $G$ has a Hamilton cycle $C$, applying the edge assertion to an edge of $C$ already gives a second cycle $C'$. An edge in their symmetric difference has both counts positive, so their sum is at least twelve. On $K_5$ there are $4!/2=12$ cycles; fixing an edge gives six using it and six avoiding it.

## Graph expressions

A fragment has a labelled bag of $b\le5$ **boundary** vertices, with no graph edges yet inside the bag. Every vertex outside the bag is finished at degree four; boundary degrees $d_i$ are at most four. Use the following operations, including arbitrary relabelling.

* Start at the empty bag. Introduce an isolated boundary vertex.
* Forget boundary vertex $i$. First give it $4-d_i$ new neighbours among **distinct** other boundary vertices of degree below four, then remove $i$ from the boundary. These are new simple edges, since the boundary was independent.
* Join two fragments on the same labelled boundary, identifying just those vertices and taking disjoint interiors. Add their graph degrees, rejecting sums above four.

These operations suffice: take a rooted decomposition with empty leaves, turn each parent-child change into single-vertex changes by passing through the intersection, and split nodes with several children into binary joins of equal bags. The connected-subtree property of a vertex gives a unique exit towards the root unless it is retained there. The exits of two adjacent vertices are comparable since some bag contains both. Thus, at the first exit, the other endpoint is still in the bag: every non-deferred edge is added exactly once. Vertices introduced in different children that persist to a common bag are identified at their join. There is no overlap of interior edges between children.

At a five-vertex bag we need only joins in which **at least one operand has a zero graph degree on the boundary**. At this size a term cannot be the result of forgetting (that would require six vertices in a bag). Unwrapping its same-bag joins gives a list of introductions, each with an isolated vertex. Joining the list one introduction at a time gives the required bracketing. We do not impose this restriction at smaller bags.

## What the tables count

Within a fixed fragment select edges of a possible spanning cycle. Every interior vertex must have selected degree two. The selected graph is either a forest of paths, each nontrivial path having both ends on the boundary, or one cycle already covering **all** vertices. Isolated boundary vertices in the path forest are allowed. A proper closed component can never be extended to a spanning cycle and is rejected.

A forest signature records, for each boundary vertex, one of three possibilities: unused (degree zero), saturated (degree two), or an endpoint with its mate (degree one). Mates form disjoint unordered pairs. There is also a separate finished-cycle signature. These data do not remember which saturated vertices an individual path visits: a saturated vertex cannot receive another selected edge, and paths can join only at their endpoints. Thus the pairing records exactly the connectivity needed for future operations.

For each signature $s$ count the realizing edge subsets and cap the entry at six. Drop a signature if at some boundary vertex its selected degree $a_i$ has $d_i-a_i>2$: already more than two incident edges there would be unused in a quartic spanning cycle. The number of unused edges cannot decrease on extending a fragment. This filtering does not remove any contribution to an admissible output. Entries are added and multiplied with saturation at six; capping before or after any such operation gives the same result.

* **Introduction:** append an unused vertex; a finished cycle cannot take another vertex.
* **Forgetting:** from the newly inserted star choose exactly enough edges to bring the selected degree of its centre to two. Adding a selected edge concatenates paths (an unused endpoint starts with a zero-length path). Joining two ends of the same path is legal only if it finishes a spanning cycle. Drop the centre from the resulting signature, retaining the pairing.
* **Joining:** sum products over compatible pairs of signatures. A vertex already saturated on either side must be unused on the other. Compress each path from one side to a link between its ends and concatenate it with the paths on the other side. Reject degree excess or a premature cycle. A finished cycle can be united only with the empty selection on the other side, which then has no interior vertices.

No orientation factor occurs: restricting an edge set to the two disjoint child edge sets, or to the old edges and the new star, is unique. These maps are nonnegative linear maps in the unary cases and bilinear at a join, followed by capping.

## The finite exclusion

Call an entry **small** if it is in $\{1,2,3,4,5\}$. The following rule keeps the calculation short. A table $h$ with degree vector $d$ is **covered** if, for each small coordinate $s$ of $h$, there is a retained table $a$ on the same labelled $d$ with
```math
a_s>0,\qquad a_j\le h_j\quad\text{for all }j.
```
Different coordinates may use different representatives. A table with no small entry is covered vacuously.

**Why this rule works.** Fix a positive contribution to a small output coordinate. Its contributing child coordinate (both coordinates at a join) must be small: a positive product with a factor of six is already six. Mark those coordinates and replace the child tables by covering representatives for the marks. All entries can only go down, and that particular contribution stays positive. Hence the new output is componentwise at most the old one and is still positive and small at the desired coordinate. Covering the new output covers the original mark. Structural induction now reduces the exclusion to checking closure on representatives. The argument uses equality of degree vectors, so the allowed star choices and the five-vertex join restriction are unchanged by replacement.

The exact calculation is in [verify.py](verify.py). Starting with the empty table it processes introductions, all legal forget-stars, and all degree-compatible binary joins of retained representatives (including self-joins), with all relative label permutations. An uncovered table contributes one representative to the queue. There are finitely many labelled degree vectors and capped tables; a previously covered table remains covered. The join with a graph of all boundary degrees zero can be omitted: at positive bag size any viable such operand is just the empty-interior identity, and joining closed graphs at bag size zero cannot create a graph with a nonempty boundary and a small spanning signature. The implementation also skips joins with no compatible product below six: such joins cannot give a small positive sum.

**Finite-check result.** The queue exhausts without a small entry at degree vector $(3,3)$ in bag size two. This is a fixed-point check, not a depth or vertex cutoff. By the induction above it gives the required assertion for $G-e$.

Run `python3 -I verify.py` from this directory. The check uses Python integers only. It independently enumerates edge subsets on the join of two four-armed stars and on $K_5-e$ to test pairing, early-cycle rejection and both root signatures. Removing an edge from the sharpness witness is a negative control. The verifier is not a Lean formalization.

## Lean 4 proof

[SheehanFourRegular.lean](../../lean/Conjectures/SheehanFourRegular.lean) assembles the proof. The theorems `Sheehan.edge_gap`, `Sheehan.twelve` and `Sheehan.second` give the two gaps, the lower bound and a cycle different from any specified Hamilton cycle. Graphs are finite sets of unordered pairs of vertices; a tour is a spanning degree-two edge set with no nonconstant two-colouring constant on every edge. The Hamiltonian conclusions take a nonempty vertex type, since on an empty type this cut condition would hold vacuously. There is no order cutoff.

### From the graph to six labels

* [Tree](../../lean/Conjectures/Sheehan/Tree.lean) starts from bags on an arbitrary Mathlib tree. It proves the expression decomposition rooted at the two ends of any specified edge, and the low-degree bound. [Grammar](../../lean/Conjectures/Sheehan/Grammar.lean) derives the corresponding profile grammar. A step appends a forget-star term padded with isolated vertices, which implements the five-vertex join restriction.
* [Trace](../../lean/Conjectures/Sheehan/Trace.lean) replaces pairings by the colourings of degree-one ends that extend to a monochromatic colouring on each component, retaining two flags for which colours occur on selected edges. [Table](../../lean/Conjectures/Sheehan/Table.lean) proves exact addition of degrees and multiplication/summation of counts. This presentation can retain premature closed components: the final connectivity test rejects them.
* [Cycles](../../lean/Conjectures/Sheehan/Cycles.lean) proves the edge-deletion bijection and the implication from the two gaps to twelve cycles. [Root](../../lean/Conjectures/Sheehan/Root.lean) proves that a single generated two-terminal profile gives both actual counts. [Cover](../../lean/Conjectures/Sheehan/Cover.lean) works with nonnegative integer tests on signatures, reducing the exclusion to closure under marked coverage.
* [Prune](../../lean/Conjectures/Sheehan/Prune.lean) and [Split](../../lean/Conjectures/Sheehan/Split.lean) justify removing entries with an unextendible component, separating forget-stars from joins and requiring a padded operand at size five. [Six](../../lean/Conjectures/Sheehan/Six.lean) shows that the exclusion on six reusable labels suffices for arbitrary finite graphs.

### Checking closure, not the search

Lean needs no hypothesis about `verify.py`. It checks a closed family directly, without having to reconstruct the order of its discovery.

* [Seeds](../../lean/Conjectures/Sheehan/Seeds.lean) stores the 2,030 columns in 68 blocks, one per boundary size and degree multiset. Each named signature row gives three bit planes across the block. [Book](../../lean/Conjectures/Sheehan/Book.lean) checks initial membership, row conditions and absence of the two-terminal degree vector $(3,3)$.
* [Cube](../../lean/Conjectures/Sheehan/Cube.lean), [Mix](../../lean/Conjectures/Sheehan/Mix.lean) and [Edges](../../lean/Conjectures/Sheehan/Edges.lean) implement signature operations with four 64-bit masks. [Lanes](../../lean/Conjectures/Sheehan/Lanes.lean) proves capped arithmetic on bit planes. [Product](../../lean/Conjectures/Sheehan/Product.lean) and [Issue](../../lean/Conjectures/Sheehan/Issue.lean) justify evaluating many transitions at once: one lane per column or pair of columns. A proposed cover lists column indices, not trusted comparison results. The kernel checks the orientation, valid indices and that every small output entry is covered; an empty proposal has to leave no marks.
* [Star](../../lean/Conjectures/Sheehan/Star.lean) enumerates forget-stars with all allowed padding choices. The `SheehanStars` modules check 1,794 such jobs. For joins, [Position](../../lean/Conjectures/Sheehan/Position.lean) orders the second degrees within ties of the first, [Panel](../../lean/Conjectures/Sheehan/Panel.lean) expands permutations preserving a degree assignment, and [Normalize](../../lean/Conjectures/Sheehan/Normalize.lean) proves that the resulting sweeps suffice. The `SheehanJoins` modules check 730 batches. Together these give `Sheehan.finite_exclusion`, discharging the remaining premise of the graph reduction.
* [Sharp](../../lean/Conjectures/Sheehan/Sharp.lean) proves the exact counts on $K_5$ for every edge. [Family](../../lean/Conjectures/Sheehan/Family.lean) independently establishes unbounded order using squares of cycles: for every $n\ge5$ these are simple quartic Hamiltonian graphs of treewidth exactly four.

## Scope and sources

Treewidth four is the first nonvacuous width: a nonempty graph of treewidth $k$ has a vertex of degree at most $k$ (delete redundant leaf bags, then use a vertex private to a leaf). The class has unbounded order. For example, take a chain of disjoint $K_5$'s and repeatedly splice two cycles by deleting a chosen edge from each and joining their exposed ends in pairs. For a chain, choose the splice edges in each block on its original five-cycle, using two distinct edges in an internal block. The resulting graphs are simple, quartic and Hamiltonian. The original five-vertex bags, with a four-endpoint bag at each splice, form a width-four decomposition. No planarity, symmetry, special Hamilton cycle order, or chord-factor parity is assumed.

The unrestricted degree-four conjecture is due to J. Sheehan, *The multiplicity of Hamiltonian circuits in a graph* (1975), pp. 477–480; [SOURCE.tex](SOURCE.tex) gives the statement. [Goedgebeur–Meersman–Zamfirescu](https://arxiv.org/abs/1812.05650) verified the unrestricted quartic case through order 21. [Bondy–Jackson](https://www.sciencedirect.com/science/article/pii/S0095895698918457) exclude uniquely Hamiltonian planar graphs of minimum degree four. For unrestricted order and high regular degree, [Liu–Liu–Ning](https://arxiv.org/abs/2611.06985) give $r\ge17$. The degree bound there and the width bound here concern different classes. A proof at degree four **without** a width restriction would imply all larger even degrees: removing the fixed cycle leaves a positive even-regular graph with a spanning $2$-factor, which together with the cycle is quartic.

Degree-and-matching signatures for counting Hamilton cycles on separators are standard (see [Curticapean–Lindzey–Nederlof](https://arxiv.org/abs/1709.02311)), as is width-based theorem proving with state canonization (see [de Oliveira Oliveira–Vadiee](https://doi.org/10.4230/LIPIcs.FSCD.2024.33)). Here the point is the two-terminal multiplicity exclusion, not a new algorithm for counting the cycles of a given graph.
