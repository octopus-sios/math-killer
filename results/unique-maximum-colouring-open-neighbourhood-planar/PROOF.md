# Five colours do not suffice for open neighbourhoods of planar graphs

There is a connected simple planar graph $G$ on 394 vertices with $\chi_{\mathrm{iUMo}}(G)=6$. Properness is **not** required. This disproves [Fabrici–Lužar–Rindošová–Soták, Conjecture 9.1(c)](https://arxiv.org/abs/2202.02570) (restated as [Sedlar–Škrekovski, Conjecture 1(ii)](https://arxiv.org/abs/2611.23478); only Fabrici et al. Conjecture 9.1(c) is checked against the verbatim primary source). **The Lean 4 `✅` verification (`UniqueMaximumPlanar.counterexample`) covers this 394-vertex disproof only.**

As a separate unbadged written supplement (not formalized in Lean 4, relying on Sedlar–Škrekovski Lemma 11 and Wendland's five-colour theorem), we also show that **seven** colours always suffice in the improper open-neighbourhood setting, leaving the class maximum over isolate-free planar graphs at 6 or 7. This does not decide the proper open-neighbourhood conjecture.

## A branch that rules out colour 1 at its root

In an open-neighbourhood unique-maximum colouring, the two neighbours of a degree-two vertex must have different colours. Another useful fact is that no vertex can see two copies of the largest available colour.

At a vertex $b$, attach a branch as follows, using fresh vertices each time:

1. Make seven sites $A,B,C,D,E,F,H$ and the three triangles $ABC$, $ADE$, $BFH$.
2. For each of the nine triangle edges $xy$, keep $xy$ and add a tip adjacent to $x$ and $y$.
3. Join $b$ to all seven sites and all nine tips. For each site $x$, add a guard with exactly the two neighbours $b,x$.

There are 23 vertices in a branch besides $b$. **Every one of them is a neighbour of $b$.** Its tips have degree three, not two: the neighbours of the tip for $xy$ are exactly $b,x,y$.

Suppose the palette is $\{1,2,3,4,5\}$ and $b$ has colour 1. If this branch contains no 5, its guards force every site into $\{2,3,4\}$. Its tips force the ends of each triangle edge to differ: equality would give the tip a repeated maximum above 1. So each of the three triangles uses $2,3,4$.

At least one of $A,B$ is not 4. That site belongs to two triangles meeting only at the site, and hence sees two different sites coloured 4. Its whole neighbourhood lies in the branch together with $b$, so it sees no larger colour. This is impossible. **Every branch at a colour-1 root contains a neighbour of colour 5**, even if there are other branches or other neighbours at the root; no assumption about the maximum at $b$ was needed for this implication.

Consequently, attaching **two** branches at $b$ forbids colour 1 at $b$: otherwise its open neighbourhood has two 5s.

## Backbone and contradiction

Take vertices $v_0,\ldots,v_7$ and join $v_i$ to $v_j$ if $1\le |i-j|\le3$. Add a fresh degree-two test vertex on each of the 18 edges: it is joined to both ends, **without deleting the original edge**. Attach two branches at each $v_i$, with no further identifications or edges.

In a five-colour solution all eight $v_i$ would use colours from $\{2,3,4,5\}$ by the branch argument. The backbone tests force the colours on every four consecutive $v_i$ to be distinct. Each such window therefore uses all four colours. Comparing overlapping windows gives $c(v_{i+4})=c(v_i)$ for $0\le i\le3$. Take the index $i$ of colour 5 in the first window. The distinct vertices $v_i$ and $v_{i+4}$ both neighbour $v_{i+1}$ by **original** backbone edges. This repeats the global maximum, a contradiction. Any colouring with at most five arbitrary positive integers can be relabelled in increasing order into this palette.

Six suffice for this particular graph. Colour $v_i$ by $2+(i\bmod4)$. Give colour 6 to the four tests for $v_{2j}v_{2j+1}$ ($0\le j<4$), and 1 to every other vertex. Each backbone vertex sees exactly one 6. Each backbone test sees different colours at its ends. Each branch vertex sees its root, of colour at least 2, and all its other neighbours have colour 1.

## Planarity

The backbone is a plane stacked triangulation: start with $v_0v_1v_2v_3$ inducing $K_4$, and insert $v_i$ in the face on its three predecessors for $i=4,5,6,7$. At each step the next required triangle is a new face. Each test can be drawn in a small sector along its original edge.

The seven sites and nine tips of a branch form an outerplanar graph: a triangle with a tip on each edge has an outerplane drawing with the six vertices on the outer boundary; the three such blocks are glued at single sites along a tree. Its cone with apex $b$ is planar (for instance embed the outerplane graph in a disk and draw the apex edges on the other side). Then add the guards along the edges $bx$. Each completed branch attaches to the rest at just $b$, preserving planarity. The construction has $8+18+16\cdot23=394$ vertices and $54+16\cdot57=966$ edges. A rotation system for the labelled graph is also supplied.

## A universal upper bound of seven

Let $X$ be any finite simple isolate-free planar graph. Choose an inclusion-maximal set $D$ of vertices pairwise at distance at least three (componentwise), put $U=N(D)$, and let $R$ consist of the remaining vertices outside $D\cup U$. Every vertex in $U$ has exactly one neighbour in $D$. Every vertex in $R$ is at distance exactly two from $D$ by maximality, so has a neighbour in $U$. Each $d\in D$ also has a neighbour in $U$.

Form the planar bipartite subgraph that retains just the edges from $U$ to $D\cup R$. In **this subgraph**, $D\cup R$ is independent, regardless of the edges originally inside $R$. The facial closure lemma ([Sedlar–Škrekovski, Lemma 11](https://arxiv.org/abs/2611.23478)) gives a loopless plane multigraph on $U$ with a face on exactly the $U$-neighbours of each vertex on the other side having at least two of them. In particular it retains digons for two-element neighbourhoods. Apply [Wendland's five-colour facial unique-maximum theorem](https://arxiv.org/abs/1409.2250) to that multigraph. Using the labels 2 through 6 yields a unique maximum on every required nonempty set of $U$-neighbours, including the singletons automatically.

Keep these colours on $U$ and, in the **original graph**, colour $D$ by 7 and $R$ by 1. A vertex in $U$ sees its unique 7. A vertex in $D\cup R$ sees no 7, has a neighbour in $U$, and any neighbours outside $U$ have colour 1. Its unique maximum among $U$-neighbours is still its unique maximum. No minimum-degree assumption beyond the exclusion of isolates was used.

## Exact checks

From this directory run `python3 -I verify.py`. No solver or non-standard Python package is needed. The checker reconstructs the labelled graph, counts the faces of the rotation system, checks the six-colouring at every vertex, and derives the empty clause from the five-colour CNF using `data/five.lrat.gz`. It also rejects mutations of the colouring, rotation, and proof.

The CNF has a one-hot colour vector per vertex. A degree-two neighbourhood gives five binary inequality clauses. For a larger neighbourhood there must be a colour above 1; for each pair of neighbours of the same colour there must be a higher colour in the neighbourhood. A gate shared by all pairs at a level abbreviates the latter condition: setting the gate to true requires at least one higher-coloured neighbour. At level 5 the pair is forbidden outright. This is an exact encoding: for a valid colouring set the gate precisely when there is a higher-coloured neighbour, and conversely a repeated maximum violates a clause.

The certificate uses only reverse unit propagation (RUP) in the standard LRAT format. Each addition is checked by negating its clause and unit-propagating the indicated earlier clauses to a contradiction. There are 2,762 variables, 65,928 input clauses, and 745 certified additions. To use a separate LRAT checker, export the original clauses with `python3 -I verify.py --dimacs five.cnf`, decompress the LRAT file and pass the CNF and LRAT to the checker. The certificate is for the whole graph, without symmetry-breaking assumptions.

## Lean verification

[UniqueMaximumPlanar.lean](../../lean/Conjectures/UniqueMaximumPlanar.lean) proves the counterexample in Lean 4. In namespace `UniqueMaximumPlanar`, `UM` requires a neighbour strictly above every other neighbour, with no restriction on the colour at the centre. The ordered palette `Fin k` starts at zero. The theorem `counterexample` exhibits a connected isolate-free simple planar graph on 394 vertices with least palette size six.

The graph is defined by the rows of the supplied rotation, using a common pattern for the sixteen branches. Planarity uses the combinatorial definition: for a connected nontrivial graph, cyclic neighbour orders with Euler characteristic two. The theorem `sphere` checks this directly for the witness. The face successor reverses the dart and advances one place at the new vertex. Each orbit is counted at its least dart; a checked return within eight steps justifies the bounded calculation of the unbounded orbit minimum. The totals are 1,932 darts and 574 faces.

The theorem `has_six` uses the matching tests. The proof of `not_five` does not use SAT: after the two-branch argument it finds a top colour in the first window and another in the four positions immediately following that occurrence. These positions have a common neighbour. The universal seven-colour bound above is a separate written argument, not a conclusion of this module.

[Reduction.lean](../../lean/Conjectures/UniqueMaximumPlanar/Reduction.lean) verifies the packing and colouring transfer for the upper bound. In particular, `lift_cut` turns any $k$-colour solution on the indicated side of the cut into a $(k+2)$-colour solution on the original graph. The theorem `obstruction` shows that a failure for seven colours would already give a planar bipartite subgraph with no five-colour solution on one side. It also removes redundancy: minimize the two sides by inclusion, ignoring empty neighbourhoods. Every remaining constraint uses at least two vertices and has a distinct neighbourhood. Deleting any one variable now leaves a solution. Each colour for putting the variable back must tie the maximum in some incident constraint, so five different constraints are needed. The one blocking the lowest colour must have just one other variable, since that maximum was unique.

[Closure.lean](../../lean/Conjectures/UniqueMaximumPlanar/Closure.lean) verifies the facial construction for an **embedded** bipartite graph. In `Closure.facial_closure`, the rotations at the two ends of the incidences are permutations $L,R$. Replacing each right star by a polygon keeps the old faces (cycles of $LR$) and adds one face per right vertex (cycles of $R^{-1}$). The proof checks looplessness, rotations, components, Euler characteristic and the exact vertex sets of the new faces. The theorem `Closure.transfer` carries a five-colour obstruction across this construction.

[Euler.lean](../../lean/Conjectures/UniqueMaximumPlanar/Euler.lean), [Projection.lean](../../lean/Conjectures/UniqueMaximumPlanar/Projection.lean) and [Subrotation.lean](../../lean/Conjectures/UniqueMaximumPlanar/Subrotation.lean) verify the passage from planarity to that embedded input. In `Closure.Rotation.restrict_euler`, cutting an edge leaves its darts in their cyclic rows but makes reversal fix them. To see why the Euler count is preserved, insert the pairs back one at a time. Inserting a pair within a component adds at most one face. Inserting between components merges two components and two faces. Hence the deficit $E+2C-V-F$ never decreases, where $C$ counts components, $E$ counts paired edges, and each unused row counts as an isolated component with one face. The deficit is zero both at the empty pairing and at the full spherical pairing.

The theorem `Closure.Rotation.subrotation` reads the surviving darts in first-return order. It retains one temporary mark per unused row, which cancels out in the final count. The proof also relates the unbounded orbit minima used in the definition of planarity to the abstract cycle labels. Thus `Closure.facial_obstruction` now derives a loopless sphere map without a five-colour facial solution directly from a failure of the seven-colour bound.

[Tight.lean](../../lean/Conjectures/UniqueMaximumPlanar/Tight.lean) gives an alternative reduction using only the required faces. In `Closure.Rotation.tight_obstruction`, $P$ rotates incidences around variables and $Q$ around constraints. Each variable occurs at most once in a constraint. Only the $Q$-cycles require a unique maximum. We can insist that every two variables on one intervening face (a cycle of $Q P$) already occur together in some constraint. Otherwise exchange their two successors in $P$: this merges two variable cycles and splits one intervening face. The component count and Euler characteristic stay unchanged, and no constraint acquires a repeated variable. Any solution after the merge pulls back. Iterating reduces the number of variables until no such merge remains.

The remaining step of the universal upper bound outside the formalization is the five-colour facial theorem. It is not needed for the counterexample.
