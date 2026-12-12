# Unbalanced five-cuts force a smaller noncritical permutation snark

The open problem of [Brinkmann, Goedgebeur, Hägglund and Markström (Problem 1)](https://arxiv.org/pdf/1206.6690#page=9) asks whether a **permutation snark** can have order $6\bmod 8$. See [Goedgebeur, Renders and Van Overberghe, §3.2](https://arxiv.org/abs/2411.12606) for the problem and the lower bound 54. These are cubic graphs made of two induced cycles (the rims) joined by a perfect matching of spokes, with no proper three-edge-colouring. Following the [adjacent-vertex definition of criticality](https://arxiv.org/pdf/1709.08111#page=3), a snark is **noncritical** if deleting some two adjacent vertices leaves a graph still not three-edge-colourable.

[Máčajová and Škoviera (2025)](https://doi.org/10.1016/j.procs.2025.10.294) show that existence of a noncritical permutation snark implies existence in the missing residue class. Here is a partial converse. Unlike the [four-cut reduction](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/1313/745/), this concerns cuts still allowed in a smallest example.

**Theorem.** Suppose $G$ is a smallest permutation snark of order $6\bmod 8$. If a five-edge-cut has two shores of **unequal** sizes, each at least 9, then there exists a **strictly smaller noncritical permutation snark of order** $2\bmod 8$.

The proof gives the following more precise orders. Write the shore sizes as $2k+1,2l+1$. Then:

* In the even case name the shores so $k\equiv0$ and $l\equiv2\pmod4$. The noncritical graph has order $2(k+5)$.
* In the odd case necessarily $k\equiv l\equiv3\pmod4$, and after possibly exchanging the shores the noncritical graph has order $2(k+2)$.

In particular, if all smaller permutation snarks are critical, **every** five-cut with both shores of size at least 9 must bisect $G$. In that case the proof also gives complementary pentagonal boundary patterns, and either half can be used twice to make an example of the same order. This does not settle existence: in particular a smallest example need not have a cut as in the theorem.

## Two paths and five ends

Both rims must cross the cut. In fact, a shore contained in just one rim and having at least 9 vertices already sends at least 9 spokes across. Thus each rim crosses exactly twice, leaving one crossing spoke. Each shore is a pair of paths with one extra vertex on one path, all vertices except that one matched internally across the paths. The sizes are as stated and the common rim length is

$$
n=k+l+1\equiv3\pmod4.
$$

Label the two ends of the first rim $1,2$, those of the second $3,4$, and the cut spoke $5$, using identical labels at the two ends of each cut edge. Choose the first rim to be longer **within** the first shore $P$; the second rim is longer within $Q$.

In any three-edge-colouring of a shore including the loose ends, every colour appears an odd number of times at the boundary: count its incidences at vertices modulo two. Hence two colours occur once and one occurs three times. Record the **pair** of singleton positions as an edge of a graph on the five labels. Two shores fit together colourably precisely when their graphs share an edge, by permuting colours. In particular the two graphs here are disjoint.

No nonisolated label can have degree one. Indeed, given a pair $ij$, follow the two-colour chain starting at $j$ using its colour and the tripled colour. It ends at some tripled-colour position $h$; switching along it gives $ih$.

Colouring all spokes alike and alternating the other two colours independently on each path shows that the ends of the path with odd vertex count both have edges to 5 in the boundary graph. Thus in the even case $P$ has $15,25$ and $Q$ has $35,45$; in the odd case these roles reverse. Call pairs joining $\{1,2\}$ to $\{3,4\}$ **crosses**. Think of them as entries of a two-by-two array, with rows $1,2$ and columns $3,4$.

We may replace a shore by another such pair of paths, keeping its longer path on the same rim and its unmatched vertex incident to the cut spoke. The other shore has long and short lengths at least 5 and 4, so the resulting cycles are simple and induced and all spokes still run between them. The replacement with short length zero is a single vertex on the long side and a wire (join the two ends) on the other.

## Odd case

If $P$ has no cross it cannot have $12$ by the degree rule. Its two ends $1,2$ always agree. Replace $Q$ by a single vertex between $1,2$ matched to one of two consecutive vertices between $3,4$, with the other incident to 5. Even deleting both of these consecutive vertices cannot yield a colouring: the single vertex between $1,2$ remains. Thus this gives a smaller noncritical permutation snark, of rim length $k+2$. By minimality this length must be $1\bmod4$, giving $k\equiv l\equiv3\pmod4$. The same argument applies with the shores exchanged.

Now suppose both graphs have crosses. We claim that $P$ has $12$ and $Q$ has $34$.

* If $k,l\equiv1\pmod4$, replacing $Q$ by the three-vertex path just described, in either orientation, must give a colouring. At the single vertex, $1,2$ differ; also 5 differs from the end of the second path at its vertex. Since $P$ lacks $15,25$, this requires a cross of $P$ in each column. Similarly $Q$ needs one in each row. Disjointness forces two complementary matchings, and the degree rule gives the claim.
* If $k,l\equiv3\pmod4$, replace $Q$ by a seven-vertex Petersen fragment with short path spoke order $1,2,3$ and long path order $2,0,1,3$, using local labels and 0 for the cut spoke. Its boundary pairs are contained in the two triangles on $\{3,4,1\}$ and $\{1,2,5\}$, with the short path oriented suitably. Indeed this fragment is the Petersen graph minus a three-vertex path: complete the two pairs of ends $\{3,4\}$ and $\{2,5\}$ by vertices, and join both new vertices to a third vertex receiving end 1. This is the Petersen graph (the resulting two five-cycles have complementary cyclic orders of their matching edges). If both pairs were differently coloured, parity would extend the colouring to those three vertices. Thus one pair agrees, giving the asserted containment. Reversing the short path interchanges 1 and 2. Minimality therefore requires that if $P$ lacks both $12,34$ it have a cross in each row, and dually for $Q$ and columns. If $P$ lacks $12$, any nonempty row of $P$ is full by the degree rule. This blocks a row of $Q$, so a cross of $Q$ in the other row forces $34$ in $Q$ by the degree rule at its column. Now $P$ lacks both $12,34$, so must fill both rows, impossible. The other assertion follows by symmetry.

Thus each row of $P$ and each column of $Q$ needs a cross by the degree rule. Disjointness again forces complementary matchings. Consequently the boundary graphs are complementary five-cycles. Either shore can now be joined to a copy of itself to make a permutation snark: exchange the rims on the copy, reversing one path, so its boundary pairs are relabelled by the four-cycle $(1\,3\,2\,4)$ fixing 5. This sends either pattern to its complement. The two possible rim lengths $2k+1,2l+1$ are both $3\bmod4$, and the smaller is less than $n$ unless $k=l$. This proves the odd case and the bisection assertion.

## Even case

Assume $k\equiv0$ and $l\equiv2\pmod4$; here $k\ge4$ and $l\ge6$. Replacing $P$ by the single vertex and wire preserves the residue, so admits a colouring by minimality. The wire joins $3,4$; hence $Q$ must contain $12$ since it lacks $15,25$. Consequently $Q$ must have a cross in each row.

Next replace $Q$ by a pentagon: three vertices on the second rim with the cut spoke at the middle vertex, two on the first, the other two spokes joining corresponding ends. Again minimality gives a colouring, for either orientation. On a pentagon the singleton positions have to be adjacent: nonadjacent positions leave the three majority-colour positions separated into runs of lengths one and two. The two consecutive majority vertices force alternating colours on their three incident cycle edges, making the two outside cycle edges of that run equal. They lead to the two singleton vertices, where this common colour would have to differ from both singleton colours and from the majority colour, impossible.

Thus $P$, which lacks $12,35,45$, must meet both diagonals of the array of crosses (the pentagon orders are $1,2,4,5,3$ and $1,2,3,5,4$). Since $Q$ needs a cross in each row, $P$ has at most one per row. It therefore takes exactly one full column, say $13,23$, leaving $14,24$ to $Q$. It cannot have $34$ since then 4 has degree one. So $P$ has exactly

$$
13,\quad 23,\quad 15,\quad 25.
$$

In particular both $1,2$ and $3,5$ are differently coloured pairs in every colouring.

Attach a vertex $z$ to $3,5$. Between its remaining end and 4 (second rim), and between 1 and 2 (first rim), insert the two paths of four vertices each obtained from the Petersen graph by deleting both ends of a spoke. Explicitly, number the four spokes on the first path in order $1,2,3,4$ (local numbering); take order $3,1,4,2$ on the second, starting near $z$. In every colouring of this four-pole the two ends of the first path must have equal colours: if different, the other two ends have that same pair of different colours by parity, and one could restore the deleted spoke and its endpoints to colour the Petersen graph. This contradicts the constraint on $1,2$, so the new graph is a permutation snark.

Delete $z$ and the first vertex of the second inserted path. A colouring of the remainder could restore $z$ since the colours at $3,5$ are distinct. Here, as usual, loose ends left by vertex deletion can be coloured freely subject to properness at the surviving ends. But a colouring with just one vertex missing extends to that vertex by parity on its three ends. This proves noncriticality. The rim length $k+5$ is $1\bmod4$ and strictly smaller than $n$.

## At most one large cut

As a consequence, if every smaller permutation snark is critical, $G$ has **at most one** five-edge-cut with both shores of size at least 9 (counting a cut and its reverse only once).

Indeed, two distinct bisections would have shores $X,Y$ of size $n$ which, after possibly complementing $Y$, satisfy

$$
n/2 \le |X\cap Y| < n.
$$

Both $X\cap Y$ and the complement of $X\cup Y$ have this size, at least 9 since $2n\ge54$. Each has edge boundary at least five: use the known cyclic five-edge-connectivity of a smallest example (cited in §3.2 of the source); a forest on $m$ vertices in a cubic graph has boundary at least $m+2$ for $m>0$. By submodularity, the two boundaries together have size at most $|\delta X|+|\delta Y|=10$ counting multiplicities. Both then have size five, contradicting the theorem since neither is a bisection.

## Formal verification

The Lean module [PermutationSnark6Mod8](../../lean/Conjectures/PermutationSnark6Mod8.lean) proves the stated existence theorem in two coordinate systems, in the namespace `PermutationSnark`:

* `unbalanced_five_cut` uses the pair of two-path shores (`Pole`), with boundary positions `A,B,D,F,S` denoting $1,2,3,4,5$ in **each shore's own** long-first order. The proof checks the cap constraints by finite colour calculations in the kernel. In particular it checks the necessary constraint on the remaining paths after the two-vertex deletion in the even case directly.
* `five_cut` starts with **any** two cyclic lists of the same distinct spoke names (`Rims`). Each occurrence of a name is a vertex; consecutive entries, including last and first, give the rim edges. Two Boolean functions assign the two occurrences independently to shores. The cut size counts rim transitions and spokes with differing sides. The theorem derives the shore decomposition, applies the first theorem, and transfers the witness back to two cyclic lists.

Here $n$ is the rim length, so the two order residues correspond to $n$ congruent to 3 or 1 modulo 4 respectively. `FirstAt` says all smaller candidates in the missing residue are colourable. Given spoke colours, `walk` propagates rim colours: the incoming colour must differ from the spoke colour, and then the outgoing colour is forced. Closing both walks gives `Colourable`. In `Deleted` the first two consecutive vertices of the second cycle are removed; the remaining path has two free end colours. This retains the dangling edges, including the two spokes still incident with the first cycle. `WitnessBelow` asks for a smaller graph in the other residue satisfying neither colouring predicate. Thus the proof gives a specific kind of adjacent pair certifying noncriticality.

For the uncrossing corollary, `unique_cut` takes the cited size and connectivity consequences as explicit inputs: $n\ge17$ suffices, and every cut with at least nine vertices on each side must have size at least five. It suffices to exclude `WitnessBelow`, a weaker assumption than criticality of every smaller permutation snark. Neither external bound is used in the main theorem.
