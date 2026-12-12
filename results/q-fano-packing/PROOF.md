# At most 19 beta-flats in a binary hyperplane section

**Theorem.** Let $H=\mathbb F_2^6$ and let $K$ be a set of 3-spaces such that no 2-space is in two members and every point is in five members. There are at most 19 hyperplanes of $H$ whose contained members have a common point. Thus $|X_H|\ge44$ without the spanning hypothesis in Kurz, Theorem 6.10. No extension of $K$ to a design is assumed. Attainment of 19 is not asserted.

In a putative binary q-Fano plane this implies at least 92 non-alpha points, at most 35 alpha points, and at most 19 alpha points in any one hyperplane. Indeed apply Kurz, Lemma 6.11, with $t=44$: for $n=91$ the test fails ($36<g(17)=38$), and for $n=92$ it holds ($35\ge g(16)=33$).

**Attribution.** We use S. Kurz, *Alpha-points of a putative binary q-analog of the Fano plane*, arXiv:2611.30333v1, especially Sections 3–6. Kurz proves at most 22 (Theorem 6.10) and exhibits 15 (Appendix B). The argument here excludes 22, 21 and 20 beta-flats, in *both* types of focal span. Whether 19 is attained is open; the maximum lies between 15 and 19. The finite lemmas below are checked by the accompanying standalone Python 3 script `verify.py` (integer and set operations only). The Lean proof at the end uses a different, enumeration-free argument for both cases.

## 1. Reduction and the shadow bound

Use vector dimensions; a point denotes its unique nonzero binary vector. A line has three points and a plane has seven. By the section axioms there are 45 blocks, exactly five in every hyperplane, and two blocks meet in at most one point. A focal point $q$ belongs to precisely one beta-flat $G(q)$; all five blocks through $q$ lie in it and cover it (Kurz, Lemma 3.2). Write $A'$ for the set of focal points, in bijection with beta-flats.

Suppose $|A'|\ge20$. By Kurz, Theorem 6.10, $A'$ cannot span $H$; it spans a hyperplane $F$, since a solid contains only 15 points. By Kurz, Lemma 6.1, $F$ has an alternating form $f$ with one-dimensional radical $\langle r\rangle$, and for $q\in A'$ we have $q^\perp=G(q)\cap F$ (possibly all of $F$). We write $V=F/\langle r\rangle$, carrying the induced nondegenerate alternating form. In $F$ there are five inner blocks; the other 40 blocks each have a different **trace**, a line in $F$ not contained in an inner block. Each point $p\in F$ is on $5-j(p)$ traces, where $j(p)$ counts its inner blocks.

For an affine point $a\in H\setminus F$, the shadow $T(a)$ consists of the five traces of blocks through $a$, which are disjoint as point sets in $F$. For $p\in F$, let $O(p)$ consist of the affine points on blocks through $p$; thus $p\in T(a)$ iff $a\in O(p)$, where we identify the shadow with its union. The affine part of any outer block has four points. If $p$ is focal and $G(p)\ne F$, then $O(p)=G(p)\setminus F$. For the 15 nonzero fibers $\{p,p+r\}$ of $F\longrightarrow V$, set

$$
e_a=\#\{\{p,p+r\}\subseteq T(a)\}.
$$

Double counting gives $\sum_a e_a=\sum_{\{p,p+r\}} |O(p)\cap O(p+r)|$. We will bound each side even when traces are not rigid.

**Lower bound for a clean shadow.** Fix an isotropic spread $S$ of $V$. If none of the five traces through $a$ passes through $r$, their five projected lines are distinct (two different lifts of the same line meet in the plane over it). Each projected point occurs at most twice. The number of missing points of $V\setminus0$ equals the number $e_a$ of doubled points. The sum in $V$ of all projected points with multiplicities is zero, since each line sums to zero. The sum of all 15 distinct points is also zero, so $e_a=1$ is impossible: the unique missed point would equal the unique doubled one. If all five image lines are isotropic and outside $S$, $e_a$ cannot be zero either: no two isotropic spreads of $W(2)$ are disjoint (Kurz, Lemma 4.5; verified directly in `flags()`). Thus $e_a\ge2$ for such a shadow.

More generally, if the lines of a shadow avoiding $r$ project to a spread avoiding $S$, at least **two** of them are non-isotropic. One is necessary as above; the number is even. For the latter assertion take a symplectic basis and the quadratic refinement $h(x)=x_1 x_2+x_3 x_4$. For a line $\{x,y,x+y\}$ the sum of its three $h$-values is $f(x,y)$ mod 2. Over a spread, these sums total zero, because each coordinate monomial occurs an even number of times on the 15 points. This also proves that a spread having four isotropic lines has five.

**Upper bound, fiber by fiber.** Suppose $p$ is focal with $G(p)\ne F$, and consider each outer block $B$ through $q=p+r$, with trace $L$. If $p\in L$, it contributes 4 points to the overlap, since $B\le G(p)$. Otherwise, if $L\subseteq p^\perp$, then $B\not\le G(p)$ (a contained block must pass through $p$), so $B\cap G(p)=L$ and it contributes zero. In the remaining case it contributes 2: its intersection with $G(p)$ is a line with exactly one point in $F$. Hence, in the absence of a trace through $r$, only non-isotropic traces of $q$ can contribute, 2 each.

For a pair neither of whose points is focal, consider all pairs of incident outer blocks, one at each point. Equal traces mean the same block and contribute 4. Distinct traces meeting inside $F$ contribute zero (the blocks already share a point); disjoint traces contribute at most 1. This upper bound needs only the traces, not their affine lifts.

## 2. Beta-flat span

If $F$ is a beta-flat, its focal point is $r$. The five inner blocks are the full preimages of a spread $S$ of lines of $V$. Write $X=F\setminus(A'\cup\{0\})$ and $t=31-|A'|\le11$. Each inner block containing a focal point other than $r$ projects to an isotropic line: if $q$ is such a point and $B$ is its inner block, then $B\subseteq q^\perp$ and its image contains the nonzero radical vector of the restriction to this image (namely the image of $q$). At most one inner block has all six points other than $r$ in $X$ ($t<12$). Hence at least four, thus all five, spread lines are isotropic.

Let $\Lambda$ consist of the 40 lines over the ten isotropic nonspread lines not containing $r$ (four lifts per line). All outer traces avoid $r$ and none projects to $S$. Every $p\ne r$ in $F$ lies on four members of $\Lambda$ (two lifts in each of the two isotropic nonspread planes over lines through its image), and on four traces. A trace through focal $p\ne r$ must lie in $p^\perp$ and hence be in $\Lambda$. Thus the four traces through $p$ are exactly its four $\Lambda$-lines.

If the traces are $\Lambda$, all 32 shadows are clean and $\sum e_a\ge64$. A fiber containing a focal point contributes zero to the upper bound; a fiber with neither focal contributes at most 8: each point has two traces in each of the same two planes over isotropic lines, and two traces in the same plane meet. Only the $2\cdot2+2\cdot2$ cross-plane pairs can contribute. There are at most $\lfloor11/2\rfloor$ such fibers, contradiction. This is Kurz's rigid-trace argument (Kurz, Lemma 6.7(c),(d) and Lemma 6.8, which apply once the traces equal $\Lambda$) in the required range. It does not assume the trace-rigidity lemma for $t\ge9$.

Otherwise let $U$ be omitted $\Lambda$-lines and $W$ the traces replacing them. These sets have exactly the same degree at each point, and their common support lies in $X$. The members of $W$ project to non-isotropic lines. At any point of degree $d$ in $U$, the $2d$ lines through it in $U\cup W$ cover $1+4d$ points. Thus $d\le2$ since $t\le11$.

**Finite lemma B.** For fixed nondegenerate form and fixed isotropic spread on $V$, there are exactly 240 nonempty pairs $(U,W)$ satisfying those equalities and having support of size at most 11. All have $|U|=|W|=4$, with support **ten points on ten different nonzero fibers**. In particular no trade is possible at $t=9$.

**Verification.** Choose $r=16$ and use bits 0–3 for a symplectic basis of $V$ with paired positions $(0,1),(2,3)$. Any rank-four alternating form on $F$ is equivalent to this one by a choice of basis. Enumerate the 15 isotropic lines, and the 6 isotropic spreads as disjoint five-subsets. To justify a single spread, `flags()` explicitly traverses the flags $(S,m,s)$ (spread, member, point on member) by $x\mapsto x+f(x,v)v$, $v\in V\setminus0$. These linear involutions preserve the form. Its orbit is compared to the full enumerated set of 90 flags; images lift to $F$ fixing $r$. Alternatively `--all-flags` repeats the checks on every flag. The subroutine `trades()` considers subsets $U$ of the 40 lines in increasing index order, pruning if the support exceeds 11 or a point has degree three. It visits 129165 subsets including the empty one. A nonempty $U$ requires at least three different $W$-lines, one through each point on any chosen $U$-line. For every candidate $U$ of size at least three, enumerate all $|U|$-subsets of the 80 non-isotropic lifts contained in its support. Retain exactly those with identical degree masks; each retained pair is also compared by literal point-degree counters. This yields the stated histogram without IIS code or external tables.

So in the nonempty case at most one entire fiber is contained in $X$. Such a fiber contributes at most 16 because each point lies on just four outer blocks. All other fibers contribute at most $2\cdot 3|W|=24$ **in total** by the focal-fiber overlap bound (charge a non-isotropic trace for each incident point at most once). Thus $\sum e_a\le40$. On the other hand there are only $4|W|=16$ incidences of affine points with non-isotropic traces. A shadow with $e_a=0$ needs at least two such incidences; $e_a=1$ is impossible. Hence $\sum e_a\ge 2(32-8)=48$, contradiction.

## 3. Non-beta-flat span

Every focal point $q$ then lies on exactly one inner block (Kurz, Lemma 6.2): $q^\perp=F\cap G(q)$ is a solid of the beta-flat $G(q)$ through its focal point; its unique inner block passes through $q$. Equivalently the five blocks in $G(q)$ give a spread modulo $q$, and a plane in that quotient contains exactly one line of the spread. For any inner block $B$ each focal point of $B$ lies in the radical of $f|_B$. So **two or more focal points in $B$ force $B$ to be totally isotropic**, since the restriction has rank 0 or 2. A totally isotropic 3-space must contain $r$, or its image in the 4-dimensional symplectic quotient would have isotropic dimension 3.

The five possible patterns in Kurz, Proposition 4.1, have respectively 30, 23, 21, 18, 15 points of inner degree one. The first pattern is precisely the beta-flat case, and the last two cannot contain 20 focal points. In pattern $t_3$, only one or fewer of the 21 degree-one points could be nonfocal. Each block has at least three degree-one points (at most four intersection points with the other four blocks), hence at least two focal points. Then all five are totally isotropic and pass through $r$, contradiction.

In $t_2$, the four blocks through a common point have five degree-one points apiece, and at most three of the 23 degree-one points overall can be nonfocal. All four blocks are totally isotropic, so their common point is $r$. They are the full preimages of four disjoint isotropic lines of $V$. The three remaining points of $V$ sum to zero (sum over all points and sums of lines vanish), so they give a fifth line $m$ to complete a spread $S$. As above $m$ is isotropic.

The fifth inner block avoids $r$, and projects bijectively onto a plane $M$ of $V$. This plane cannot contain any of the four used spread lines (the fifth block would share a line with its preimage). A plane contains exactly one line of a spread, by counting its seven points: a spread member meets it in one or three points. Hence $m\subset M$. There is a unique $s\in m$ with $M=s^\perp$, since $m=m^\perp$, and $s$ spans the radical on $M$. The fifth block is the graph of a linear functional on $M$ in $F=V\oplus\langle r\rangle$. Subtracting an extension of this functional from the radical coordinate in $F$ does not change the other four blocks or the form. Hence we normalize this graph to $M$ with zero radical bit. Such a change of basis on $F$ extends to $H$.

The only possible focal point of the fifth block is now $s$. This leaves 21 eligible points: 20 degree-one points of the first four blocks plus $s$. Test each choice $A$ of 20 of the 21. This only assumes $A\subseteq A'$, so covers 21 as well as 20.

**Finite lemma N.** For each of these 21 choices there is precisely one set of traces satisfying the following necessary restrictions:
1. no trace lies in an inner block; through each $p\in F$ there are $5-j(p)$ traces;
2. for $p\in A$, its incident traces are exactly the four lines of $p^\perp$ through $p$ not in its unique inner block (there are $7-3=4$ such lines).

For all 21 choices, only two traces are exceptional (contain $r$, project to $S$, or are non-isotropic). The overlap upper bound of Section 1 is 28, 34, or 36, in 16, 4, or 1 cases, respectively.

**Verification.** Normalize the flag $(S,m,s)$ using the same exact 90-flag orbit check as before. `nonbeta()` constructs the five inner blocks, computes the 21 eligible points, and omits each one in turn. `trace_completions()` takes the union of forced lines from condition 2 and the candidate pool of other lines disjoint from $A$. It enumerates all ways to top up the forced union to 40 with candidates, then checks degrees at **every** point of $F$. For each surviving trace system, `shadow_bounds()` applies the fiber-by-fiber overlap bounds using only whether a fiber meets $A$ and whether two traces coincide, intersect or are disjoint; a point outside $A$ is never assumed focal. It also counts the exceptional traces. No SAT instance or rejected lift is being used as a certificate.

Since each exceptional trace contributes at most four affected affine points, at least $32-2\cdot4=24$ shadows are clean, giving $\sum e_a\ge48$. This contradicts even the largest upper bound 36. All cases are excluded, proving the theorem.

## Replay and integrity check

Run `python3 verify.py` from this directory. The finite lemmas do not rely on group, SAT or geometry software. `python3 verify.py --all-flags` repeats for all six spreads and all 90 marked flags. The default run also corrupts a balanced trade by replacing one of its four lines by another distinct eligible line; the pointwise checker must reject it. Running `python3 verify.py --mutate` feeds the corrupt trade directly to the checker and intentionally exits nonzero.

## Lean verification and an enumeration-free proof

[QFanoPacking.lean](../../lean/Conjectures/QFanoPacking.lean) proves the following statements in the namespace `QFanoPacking`:

- `section_bound`: at most 19 beta-flats and at least 44 nonfocal points in every abstract section.
- `design_bound`: at most 35 alpha points, at least 92 non-alpha points, and at most 19 alpha points in each hyperplane of a putative design.

The ambient module is any finite binary vector space; the section or design is on a subspace of dimension six or seven, respectively. In [Basic](../../lean/Conjectures/QFanoPacking/Basic.lean), `pts` removes the zero vector, `Section` imposes precisely the plane dimensions, intersection bound and fivefold point coverage, and `FocalAt` uses all contained blocks. [Design](../../lean/Conjectures/QFanoPacking/Design.lean) requires a unique plane through every line. Its `Alpha` uses inverse images in the quotient by the point: the solid spanned by two derived lines lifts to the sum of their two blocks, and the spread lines in it are precisely the blocks through the point in that sum. The numerical transfer uses a direct Griesmer argument: from 36 or more alpha points, successively enlarge the zero subspace by one dimension, securing at least 1, 2, 4, 7, 12 and finally 20 alpha points. At each step the points outside the current subspace split among the extensions according to their nonzero cosets.

The Lean proof includes the polarity, spanning case and spread obstruction used above. It does **not** rely on the Python enumerations or claim to verify their histograms. Here is how it replaces them. See the [helper modules](../../lean/Conjectures/QFanoPacking/).

**Spread graph.** In the symplectic four-space modulo the radical, fix a totally isotropic spread $S$. Use the other ten totally isotropic lines as nodes. The fifteen points are edges: each belongs to two nodes. This cubic graph has no triangles or quadrangles (`Grid.no_tri`, `Grid.no_square`). For example, two nodes admitting two common neighbors would be disjoint. The third point of one common neighbor lies on a spread line missing both nodes (a point off a totally isotropic line is orthogonal to just one point on it), so the two nodes meet at least two common spread lines. This gives four transversals, impossible since they meet the first node in distinct points. Among any five nodes there are at least two internal edges: otherwise at least three nodes are isolated within the five and their neighborhoods occupy at least six of the other five nodes. This is also the obstruction to two disjoint isotropic spreads.

**Uniform shadow inequality.** Suppose the foci number at least 20 and span the hyperplane $F$. At least four inner blocks are totally isotropic (`Flat.four`), and their images extend to such a spread. Call a lift of an edge *marked* if it is focal and in an actual inner spread member. Let $k$ count edges with no marked lift. For a node $L$, let $v_L$ count outer blocks projecting there via their traces; let $n$ count the other outer blocks. Then

$$
v_L\le4,\qquad \sum_L (4-v_L)=n,\qquad n+k\ge8.
$$

Indeed each lift of an edge of $L$ is on at most two of the traces counted by $v_L$ (choose the lift at a second edge). A marked point has four outer blocks, distributed two apiece over its two nodes. So an edge with two marks forces both nodes full, while two distinct edges of one node with a mark each force at least three traces there.

At least $32-4n$ affine points have shadows entirely on nodes. Each such shadow uses five distinct nodes, hence doubles at least two edges. A doubled edge is unmarked: if one lift were marked, one of the two blocks would contain it, putting the affine point in its beta-flat. Both traces are orthogonal to that lift, so the two blocks would both lie in its beta-flat and hence both contain the lift. Each edge can be doubled at most eight times: for the two nodes there are two assignments of different lifts, at most two blocks per assigned lift, and at most one common affine point per block pair. This proves $2(32-4n)\le8k$ (`Flat.shadow_bound`).

**Four inner spread members.** Let $A$ be the missing member lifted to $F$, and $C$ the fifth inner block. The latter avoids the radical: otherwise any point of $C$ outside $A$ would give a shared line through the radical with one of the four actual spread members. At least 19 focal points must be outside $A$ and $C$, since $C$ has at most one and every focal point in $A$ must lie in $C$. Counting this complement gives $A\subseteq M=C+\langle r\rangle$ and shows that at most one point of the complement is unmarked. Hence $k\le4$: three edges of $A$ and at most one more. Every node outside $M$ has two edges outside $M$, hence one doubly marked edge and is full. At most two nodes are inside $M$, since any two meet and there are no triangles. They meet on $A$, so among their edges off $A$ only one can lack a mark. Each node inside $M$ therefore contributes at most one unit of deficit, with at most one extra unit overall. This gives $n\le3$, a contradiction (`Flat.missing_absurd`).

**Five inner spread members.** Write $w_L=4-v_L$. Let $T$ be the positive-deficit nodes, $t=|T|$, and $m$ the number of edges touching $T$. Then $m+k\le11$, since each touched edge lacks at least one focal lift and each unmarked edge lacks both. Each of the six lifts at a node $L$ is on four traces. A trace projecting to $L$ contributes three incidences, one projecting to a neighbor contributes one, and any exceptional trace contributes at most one. Hence

$$
24\le 3v_L+\sum_{J\sim L}v_J+n,
\qquad
3w_L+\sum_{J\sim L}w_J\le n.
$$

If $k\le1$, every node has at least two edges with marks, so $w_L\le1$, $t=n\ge8-k$, and $3t\le2m\le22-2k$, impossible. Otherwise $m\le9$ and $n\ge8-k\ge3$ since $2k\le11$.

Write $d_L$ for the degree in the graph induced by $T$. The walks of lengths one and two from a fixed node, without immediate returns, have distinct endpoints. Thus $\sum d_L^2\le t(t-1)$, giving $4\sum d_L\le t^2+3t$. As $\sum d_L=6t-2m$, we have $t\le4$. If $t=4$, every degree is positive (deleting an isolated vertex would leave degree sum at least six on three vertices). Summing the weighted inequality gives $\sum d_L w_L\le n=\sum w_L$, so all degrees are one, contradicting $6t-2m\ge6$. Thus $t=3$ since $3w_L\le n$ and the weights sum to $n$. All three weights equal $n/3$ and the nodes are pairwise disjoint. Then $m=9$, $k\le2$ and $n\ge6$. Each of the three nodes has deficit at least two and thus at least two unmarked edges, impossible (`Grid.limitations`, `Flat.trade_absurd`).
