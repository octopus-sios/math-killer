# The exact saturation number for degree-monotone paths on five vertices

This answers [Caro–Lauri–Zarb, §4, Problem 7](https://arxiv.org/abs/1409.5213v1) ([journal version](https://doi.org/10.7151/dmgt.1817), p. 568). Write $n=6j+r$, $0\le r<6$. For $n\ge6$ the answer is

$$
h(n,5)=7j+c_r,\qquad
(c_0,c_1,c_2,c_3,c_4,c_5)=(0,2,4,5,6,7),
$$

**except** that $h(9,5)=11$. Also $h(5,5)=9$, and for $n<5$ only the complete graph works. In particular

$$
7n\le 6h(n,5)\le 7n+10\qquad(n\ge6).
$$

The main point for exactness is a gap: for $n\ge5$, defect $6m-7n$ below five forces either defect zero or the exceptional size pair $(9,11)$. The graph need not be connected.

**Verification scope.** Lean proves the exact minimum at every order (including the exceptional values), and the gap for every admissible graph on at least five vertices.

**Prior work.** The ladder, the $K_4$ and $K_5-e$ fillers and the leading upper coefficient are due to Caro, Lauri and Zarb (Theorem 2.5 and Proposition 2.8); see also their leaf obstruction (Lemma 2.2). Our seven-vertex block is their $G_3$ after Lemma 2.2 (rim $1,4,2,6,3,5$, hub $0$). We use the construction, not the stated path order for this instance: $4,1,0,2$ is already nondecreasing. Saturation and compatibility with the ladder are checked below.

We build directly on Zixuan He, [*Degree-monotone path saturation: linear edge bounds and explicit insertion obstructions*](https://doi.org/10.5281/zenodo.25122257), especially §§2.1–2.3 and Theorem 3. His stated lower bound (Theorem 1) specializes to $n+\lceil(n-3)/12\rceil$. His insertion tests and incidence count already give the ingredients for the coefficient $7/6$ in the leafless case with $mp=4$: runs have length at most two outside a possible triangle component, and at most one high vertex has only low neighbours. We give the arguments in full to cover smaller path orders, leaves and global constants, and then analyze the small defects. We do not claim the basic insertion method as new.

## Local restrictions

Let $G$ be a finite simple undirected graph with $n\ge5$ vertices and $m$ edges, avoiding a degree-monotone path on five vertices but admitting one after **every** nonedge insertion. Paths are simple; count vertices and read in the nondecreasing direction. Both inserted endpoints gain one degree, and paths need not use the inserted edge. A vertex is *low* if its degree is at most two and *high* otherwise. A *sink* has no strictly higher neighbour.

**Sink test.** On joining two nonadjacent sinks the only possible five finishes with the new edge. Indeed, either promoted endpoint has strictly higher degree than all its old neighbours. If the path meets only one endpoint it must end there and still works at the old degrees. Thus in the original graph there must be a nondecreasing four-vertex path ending at the lower sink (either in a tie), avoiding the other.

**No four consecutive low vertices.** Suppose $a,b,c,d$ are such a path in the ordinary sense. Vertices $b,c$ have degree two. If there is a fifth vertex $e$ adjacent to $d$, then $d$ also has degree two. Both $a,e$ must be leaves, since otherwise one direction gives a monotone five. But $b,d$ are now nonadjacent sinks: a four-vertex path ending at either and avoiding the other is impossible (approach through a leaf or through $c$). This also excludes an extension at $a$ by reversal. Thus the four form a whole component and $bd$ is missing. Inserting it cannot help: fewer than five vertices are affected in this component and nothing changes elsewhere.

**Leaf test.** Every vertex $u$ of degree at most one must be adjacent to every sink $v$ of degree at least two. Otherwise join them. The promoted $v$ is terminal whenever used, including against $u$. If $u$ starts the path it must go by its old edge, which still works when the degrees are restored, as does a final step into $v$ by an old edge. If $u$ occurs later it either ends the path or goes straight to $v$ at the end (it has at most one old neighbour). Then its three immediate predecessors and $u$ form an old path of four low vertices. Paths avoiding $u$ give nothing new either.

The maximum degree $\Delta$ is at least three. Otherwise any two sinks are adjacent by the sink test and the low-path restriction. A nonsink has degree one and sees a vertex of degree two, so is adjacent to every maximum by the leaf test. A maximum would be universal, impossible. In particular there are no isolates. If there is a leaf, its neighbour $z$ is the unique maximum and the only high sink. There cannot be two leaves: they would both see $z$, and joining them gives no five since a path touching the pair can only start there and stop at $z$ at the latest.

**High neighbours.** Every degree-two vertex sees a high vertex. Otherwise it is a sink, and joining it to a maximum would require a four-vertex old prefix ending there, necessarily all low. Therefore degree-two vertices occur as singles (two high neighbours) or in pairs (each with one high neighbour). Call a high vertex *bare* if it sees no high vertex. A bare vertex is a sink and cannot end an old monotone four: the three predecessors would be low, with the middle one having no high neighbour. Hence by the sink test at most one vertex is bare, and it must be a maximum.

**No mixing.** Suppose a cubic vertex $p$ has just one high neighbour $q$, a maximum. Then $p$ cannot see both a single and a paired vertex $x$. Insert $xq$. The raised $q$ is terminal, so a new five must use $x$, now of degree three. If it reaches $x$ from $p$, there is at most the single before $p$ and only $q$ can follow $x$. Otherwise there is at most the mate before $x$ and at most $p,q$ after it. Neither gives five.

## Counting and the leaf case

Write $b=m-n$, let $H$ count high vertices, $L$ leaves, $S$ singles, and $I$ the number of oriented high-to-high incidences (twice the number of edges between high vertices). Put $T=\sum_{x\ \mathrm{high}}(d(x)-3)$. Then

$$
H+T=2b+L,\qquad
3H+T=I+n-H+S,\qquad I\ge H-1.
$$

The first identity is the degree sum. In the second, each low vertex accounts for one incidence at a high vertex, plus another if single. Define the defect

$$
D=6m-7n=6b-n=2T+I-H+S-3L.
$$

For $L=0$ we immediately have $D\ge0$: if $T=0$, both $H$ and $I$ are even. We classify all cases $D\le4$.

Suppose first $L=1$ with leaf $u$ at $z$. Each other high vertex sees a strictly higher neighbour by the leaf test, so $I\ge2(H-1)$. In fact **there are no pairs**. Suppose $x,w$ form a degree-two pair with $x$ adjacent to a high vertex $p$. Insert $ux$. Now $u$ has degree two with both neighbours higher, and $x$ has degree three with neighbours $u,w,p$. Any five involving $u$ must start $u,x$: after $u,z$ the only possible continuation is $x$ if $\Delta=3$, and then the path stops. Replace $u$ by $w$ to obtain an old five: the suffix after $x$ has degrees at least three. For a path through $x$ but not $u$, lowering $x$ back works unless its predecessor is $p$ of degree three. Then $x$ must be last. The four old vertices ending at $p$ would extend to any strictly higher neighbour of $p$. Thus $p$ is the high sink $z$ and $\Delta=3$. The three predecessors must all be low since the maximum is unique, impossible as the middle one sees no high neighbour.

Consequently $S=n-H-1$ and

$$
n=2H+b+1-I/2\le H+b+2.
$$

If $H=1$, then $n\le b+3$ and $n\ge5$ implies $D>4$. Otherwise the unique maximum has degree at least four, $T\ge1$, so $H\le2b$ and $n\le3b+2$. For $D\le4$ this gives $b\le2$. Since $n\ge5$ and $n\ge6b-4$, either $b=1,n=5$ or $b=2,n=8$; both force equality. Thus $H=2b$, $T=1$, $I=2(H-1)$. Vertex $z$ has degree four and all other highs are cubic and adjacent to it, with no edges between them. Insert the edge from $u$ to any such cubic. All degree-two vertices are now independent, as are the remaining degree-three vertices, and only two vertices have degree four. A monotone path has at most four vertices. This disposes of leaves, without assuming that $mp(G)=4$.

## Small defects with a vertex of degree at least four

Now $L=0$ and $D\le4$. We have $T\le2$. Suppose $T>0$, and let $z$ be a maximum. Then $z$ sees a paired vertex $x$. Indeed, if it has $k$ high neighbours and no such $x$, then $S\ge\Delta-k$. For $T=1$ the maximum is unique, so all other highs are nonbare, $I\ge k+H-1$, giving $D\ge5$. For $T=2$ even $I\ge k+H-2$ gives $D\ge6$.

If there are two maxima, both have degree four and all other highs are cubic. Join $x$ to the other maximum $y$. Its new degree five makes $y$ terminal, and a five avoiding $x$ would still work before insertion. The promoted $x$ has degree three, so can have at most its low mate before it (the mate's other neighbour is high), and only $z,y$ can occur after it: leaving $x$ immediately reaches degree at least four. This is impossible.

Thus $z$ is unique and other highs are cubic. If any such vertex $y$ misses $z$, join $x$ to $y$. Now $y$ has degree four and is higher than all its old neighbours. Again a five avoiding $x$ is impossible. The promoted $x$ can have at most its mate before it, and can continue only to $z$ or $y$, both terminal. So $z$ is adjacent to every other high vertex. In particular

$$
4\ge D\ge 2T+H-2+S.
$$

* For $T=1$, $H$ is odd and at most three. If $H=3$, then $I\ge4$ is even and $D=I-1+S\le4$, so $I=4$ and $S\le1$. Each cubic has only $z$ as high neighbour. A lone single would be incident with at least one of the cubics, forcing its other low neighbour to be paired, contrary to no mixing. Thus $S=0$ and $D=3$, hence $b=2,n=9$. If $H=1$, we have just two triangles sharing $z$, on five vertices. Joining a low vertex of one to a low vertex of the other leaves two nonadjacent degree-two vertices, ruling out a monotone spanning path.
* For $T=2$, $H$ is even, so $H=2$, $S=0$. The two highs are $z$ of degree five and $y$ of degree three. Join $x$ to $y$. A path through $x$ has at most its mate before it and at most $y,z$ after it. Avoiding $x$, at most two consecutive low vertices and the two highs are available. This too fails.

## Small defects with all highs cubic

It remains to consider $T=L=0$. Let $F$ be the graph induced by the high vertices; $H=2b$ is even. Call a vertex of $F$ *bad* if it cannot end an old monotone path on four vertices. By the sink test any two bad vertices are adjacent.

A four-vertex path in $F$ forces a whole $K_4$ component. Neither end can have any neighbour outside the path (prepend or append in the appropriate direction), so both ends see the other three vertices, and the middle two are adjacent. Other components are isolates, edges, three-vertex paths, three-leaf stars or triangles. Indeed, in a connected graph with longest path on three vertices any extra vertex attaching to that path can only attach to the middle; the ends cannot then be adjacent and the maximum degree is at most three; no path of two edges can run out from the middle to new vertices.

A $K_4$ already contributes eight to $I-H$, and at most one unit can be lost elsewhere, from an isolate. So it is excluded. In a triangle of $F$ each vertex must have a single as its third neighbour: a pair followed by the triangle would be a five. No two vertices of the triangle can share a single $w$. Otherwise join $w$ to the third vertex of the triangle. That third vertex becomes terminal of degree four. The other two and $w$ now have degree three and all their neighbours in these four vertices. No new five is possible, since a path through these three cannot enter or leave except via the terminal vertex, and one using only the raised terminal among the four restores. Thus a triangle contributes three to $I-H$ and requires at least three singles. Even allowing one isolate gives $D\ge5$.

The centre of any remaining star with two or three leaves in $F$ is bad. Each leaf in $F$ has only singles as low neighbours, since a preceding pair followed by three highs is forbidden. Entering the centre from such a leaf therefore supplies at most two predecessors, and entering directly from low vertices also supplies at most two. An isolate is bad as well. Hence at most one such star or isolate occurs. A three-leaf star would contribute two to $I-H$ and need at least three singles (six incidences), with no isolate allowed. A two-leaf star or isolate alone among edge components contradicts even $H$.

Thus $F$ is a matching covering the highs. Consider an edge $pq$. By no mixing, the two low neighbours of $p$ are of the same kind. If both low neighbours of $p$ are singles, then $q$ is bad: entering $q$ through $p$ cannot give three predecessors, nor can entering through a low vertex. Hence all highs incident to singles belong to just one matching edge. Any single must then join those two highs by a two-edge path, and the preceding no-mixing rule forces two such singles. This gives a four-vertex component with a missing edge, impossible. Therefore $S=0$, giving $D=0$.

## Deducing the minimum

For $n\ge5$ we have proved that either $D=0$, or $(n,D)=(9,3)$, or $D\ge5$. For $n=6j+r\ge6$ we have $D=6(b-j)-r$. Thus $b\ge j$ at $r=0$, $b\ge j+1$ at $r=1$, and $b\ge j+2$ at $2\le r\le5$ apart from $n=9$, where $b\ge2$. At $n=5$ it gives $m\ge7$. If $m=7$, two of the three missing edges share an endpoint; insert the third. In the resulting graph the degree-two vertex sees only vertices of degree four, so cannot start a monotone spanning path through the degree-three vertices. If $m=8$, any insertion leaves $K_5$ minus an edge, whose two lowest-degree vertices are nonadjacent. Thus $m\ge9$ and $K_5$ minus one edge works.

## Blocks attaining the bounds

Use the following blocks. A string of two labels denotes an edge, and A denotes vertex 10.

| Block | Edges | Edge count |
| --- | --- | ---: |
| 4 | 01 02 03 12 13 23 | 6 |
| 6 (ladder) | 01 02 04 13 15 23 45 | 7 |
| 7 | 01 02 03 14 15 24 26 35 36 | 9 |
| 8 | 01 02 03 04 12 15 26 35 37 46 47 | 11 |
| 9 | 01 02 06 12 17 28 34 35 45 36 47 58 | 12 |
| 11 | 01 02 03 04 15 16 25 26 37 39 48 4A 78 9A | 14 |
| exceptional 9 | 01 02 03 04 15 17 26 28 34 56 78 | 11 |

For $r=0,1,2,3,4,5$ respectively start from a single block of order $6,7,8,9,4,11$ and pad with disjoint ladders to order $n$. For $n=9$ use only the exceptional block instead. The counts give the formula.

For completeness the finite checks are as follows. Each block avoids a five and admits one after each internal insertion. For each nonexceptional block and a disjoint ladder, every joining edge also gives a five. These checks suffice since a path before insertion stays in one block, and inserting an edge affects only its incident blocks. No compatibility between two seven-vertex blocks, for example, is needed.

The checks are kernel proofs in Lean, also reproducible by the independent integer verifier below. In each graph tested, start from every vertex; from a current path of fewer than five vertices recurse on every unused neighbour of its last vertex whose degree is at least that of the last vertex. Reaching five is success. This enumerates exactly all nondecreasing simple paths up to five. Test for failure before insertion and success for each required insertion with the new degrees.

## Reproduction and formal scope

Run `python3 results/degree-monotone-saturation-five/verify.py` from the repository root for the finite blocks, bridge tests, independent order-five check and an edge-replacement mutation test.

The Lean proofs are in [DegreeMonotoneSaturationFive](../../lean/Conjectures/DegreeMonotoneSaturationFive.lean) and [DegreeMonotoneSaturationFiveExact](../../lean/Conjectures/DegreeMonotoneSaturationFiveExact.lean). They use arbitrary finite vertex types with symmetric loopless Boolean adjacency. `Graph.after` tests the new adjacency and the two degree increments, without requiring the path to traverse the inserted edge. `Graph.Minimum` uses the least feasible edge count, including attainment. In namespace `DegreeMonotoneSaturationFive.Graph`:

* `upper` gives the constructions at every $n\ge6$, using kernel-checked block and bridge lemmas and closure under adding ladders.
* `defect_gap` proves that every admissible graph of order $n\ge5$ has $6m=7n$, $(n,m)=(9,11)$, or $6m\ge7n+5$. At order five Lean checks ten independent adjacency bits, reducing by degree sorting; the argument at larger orders is structural.
* `exact_minimum` proves $h(n,5)$ at all orders; `exact_residues` gives the displayed six-residue formula including the exception. `atFive` and `atNine` specialize to the two small values.
