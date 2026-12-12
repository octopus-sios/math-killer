# A fixed poset with square-root induced saturation on a subsequence

**Counterexample to Conjecture 10** of [Ivan and Jaffe, *The Bounded-Linear Dichotomy Holds for all 4 Point Posets*, arXiv:2610.06527v1, §5](https://arxiv.org/abs/2610.06527). This also disproves the bounded-or-at-least-$n+1$ conjecture of Keszegh, Lemons, Martin, Pálvölgyi and Patkós (Conjecture 1 there).

Write $V_b$ for a point below $b$ incomparable points, and $\Lambda_b$ for its dual. Use disjoint union (no comparisons between summands). Our poset $P$ consists of

$$
 V_2,\quad V_8,\quad \Lambda_2,\quad \Lambda_8,\quad \text{and 29 isolated points}.
$$

**Theorem.** For every integer $m>128$ coprime to 14, with $n=2\cdot14^5 m^2$,

$$
 \operatorname{sat}^*(n,P)\le 8\cdot14^3 m+2.
$$

Also $\operatorname{sat}^*(n,P)\to\infty$ over **all** $n$. Thus at the indicated dimensions **every** minimum induced-$P$-saturated family misses at least one coordinate direction.

Here a family is saturated if it has no induced copy of $P$ but adding any absent set creates one. We do not need to determine the exact minimum. Indeed, a family with a one-step pair in every direction has size at least $n+1$: select one edge in each direction; a cycle is impossible by parity in any direction used on the cycle. Our upper bound is smaller.

To see divergence, any saturated family must contain the full set, since $P$ has no point comparable to everyone. Suppose two distinct coordinates $i,j$ occur in precisely the same sets. Take an inclusion-minimal member $A$ containing both. The absent set $A\setminus\{i\}$ has exactly the same order relations as $A$ to all other members: any member strictly below $A$ misses both coordinates, and any member containing the new set contains $A$. A copy using the new set must use $A$ too, by substitution. But every comparable pair in $P$ has a third point comparable to just one of the two (another leaf of the same fork). This contradiction gives $n\le 2^{|\mathcal F|}$ for every saturated family $\mathcal F$.

## 1. Four axes and a counting rule

We describe a family with bottom, top and four mutually incomparable parts called axes. In each axis there are $k=14^3m$ lower sets $L_a$ and $k$ upper sets $U_b$, each level an antichain. Write $D_b$ for the complement of $U_b$, called its hole. We suppress the axis index when clear. The labels on each level belong to the group

$$
 G=(\mathbb Z/14\mathbb Z)^3\times\mathbb Z/m\mathbb Z.
$$

Within an axis the only strict comparisons are $L_a\subsetneq U_b$ when $b-a\notin S$, with $S$ specified below. Call $a,b$ **neighbors** when $b-a\in S$: thus the bipartite graph records *missing* comparisons, i.e. $L_a\cap D_b\ne\emptyset$. It is 7-regular with no four-cycle.

These rules already imply **freeness**. Neither extreme can participate. Each fork lies in one axis. Two oppositely oriented forks there would give a four-cycle on two leaves of each. Two equally oriented forks would require the center of the smaller to have all eight leaves of the larger as neighbors. So the four forks must use distinct axes.

Beside a $V_b$ in one axis there are at most seven pairwise incomparable points incomparable to the whole fork. Indeed any such upper must neighbor the center, and at most one such lower is possible, since it must neighbor two specified leaves. In the presence of that lower, at most one upper is possible since it must neighbor both that lower and the center. Dually the same bound holds for $\Lambda_b$. This allows at most 28 isolated points, not 29.

The idea for saturation is to use an absent set either as the 29th isolate or as part of a configuration that leaves many more isolates available. In particular we will sometimes put both small forks in a single axis with the help of the new set.

## 2. A shift set and its propagation property

Number the rows of the following array from 0 to 6. Take them as $S$, reducing the entries in the indicated group.

$$
\begin{pmatrix}
-3&-3&-3&1\\
-2&-2&-2&2\\
-1&0&1&4\\
0&1&0&8\\
1&2&2&16\\
2&3&-1&32\\
3&-1&3&64
\end{pmatrix}
$$

Every one of the first three projections runs through $J=\{-3,-2,\ldots,3\}$. The nonzero ordered differences of distinct rows are all distinct: in the last coordinate this follows from the power of 2 dividing a difference and then its odd part, with no wraparound ambiguity since $m>128$. This proves the claimed absence of four-cycles.

For any $s\in S$, differences among $S\setminus\{s\}$ generate $G$. For the first three coordinates, the quadruples of indices

$$
 (0,1,2,4),\quad (0,1,3,4),\quad (0,2,3,5),\quad (1,2,3,5)
$$

have determinants $-1,1,-1,-1$ respectively (subtract the first triple from each of the other three). At least one quadruple survives. For the last coordinate, two consecutive indices survive, giving a power of 2, a unit. The projections combine by coprimality: multiply differences by $m$ or 14 to kill the other factor.

**Propagation lemma.** Color each lower label full or active and each upper label hit or unhit. Suppose all neighbors of a full label are hit. If some lower is full and some upper unhit, then either

* an active lower has two hit neighbors and a nonneighbor that is unhit, or
* a hit upper has two active neighbors and a nonneighbor that is full,

provided that for every unhit upper there is a nonneighbor that is active, and for every full lower there is a nonneighbor that is hit.

**Proof.** Suppose neither alternative holds. If there are one to five unhit uppers, take an active nonneighbor of one: at least two of its neighbors are hit. If there are six or seven, take any unhit upper. Its seven neighbors are active and each other unhit upper meets at most one of them in its neighborhood. Thus one of the seven has no other unhit neighbor, again impossible. Consequently there are at least eight unhit uppers, and dually at least eight full lowers. Every active lower now has at most one hit neighbor, and every hit upper at most one active neighbor.

There is an active lower $a$ incident to a hit upper $a+s$. Indeed otherwise the graph separates into full/hit and active/unhit, contrary to connectivity (two-step walks on lower labels give all differences of shifts). For $t,u\in S\setminus\{s\}$, the lower $a+s-u$ is full, and the upper $a+t$ is unhit. Hence $a+t-u$ is active and its neighbor $a+t-u+s$ is hit, being adjacent to $a+s-u$. We have reproduced the starting condition with the same $s$. By generation after deletion of $s$, every lower is active, a contradiction. $\square$

## 3. Realizing the axes on one ground set

Use two blocks of ground points, $A$ and $B$. Each point carries a label in $G$ at each of the four axes, and at that point the axes have the following types:

|block|axes 1, 2|axes 3, 4|
|---|---|---|
|$A$|row|column|
|$B$|column|row|

The label of a point on a row axis is a lower label $a$: put the point in $L_a$ and in the seven holes with labels $a+S$, and in no other lowers or holes on that axis. On a column axis the label is an upper label $b$: put the point in $D_b$ and in the seven lowers with labels $b-S$, and in no other holes or lowers there.

### The pair rule

Color the edges of the complete graph on the axes with three colors by the three perfect matchings. For each pair of axes, look at the coordinate of their labels indexed by that edge's color among the first three coordinates. In each block we want every ordered pair of labels on those axes **exactly once** subject to a single condition: the sum of those two coordinate entries modulo 14 must be

* 0 for two rows;
* 7 for two columns;
* 0 in block $A$ and 7 in block $B$ for opposite types.

To achieve this, choose one residue modulo 14 on each of the six edges, with sum zero. At its smaller endpoint enter this residue and at its larger endpoint enter the prescribed sum minus the residue. This fills the first three coordinates of all labels. Independently, assign the last coordinates in axis order as

$$
 x,\quad y,\quad x+y,\quad x+2y,\qquad x,y\in\mathbb Z/m\mathbb Z.
$$

Use one point for each such choice in each block. Two labels satisfying their condition determine the residues on five edges, hence the sixth, and determine $x,y$ since $m$ is odd; conversely these choices realize the labels. This proves the rule and gives $2\cdot14^5m^2$ points. Each label occurs $k/14$ times per block at its axis.

### Intersections

Within an axis the lower-hole intersections realize exactly the specified graph. For distinct axes $i,j$ consider a lower $L_a$ on $i$ and hole $D_b$ on $j$. Denote by $z$ the sum of the corresponding color entries of $a,b$.

1. If the axes form one of the pairs $\{1,2\},\{3,4\}$, their types coincide. In the row block a common point must have labels $a,b-s$ for $s\in S$, giving $z\in J$. In the column block it must have labels $a+s,b$, giving $z\in 7-J$. These residue sets partition the residues. Since the shift projection is bijective onto $J$, **exactly one** common point exists.
2. Otherwise let $c$ be the prescribed sum in the block where $i$ is row and $j$ column. A common point there has labels $a,b$, so exists exactly once for $z=c$ and never otherwise. In the other block it has labels $a+s,b-t$ for $s,t\in S$, so the possible sums $z$ run through $c+7+J-J$, all residues except $c$. Thus there is always an intersection, and **any intersection witnessed in the row-column order is a singleton**.

This proves that no lower is below an upper of another axis. On each axis the lower sets are mutually incomparable by the row points, and the uppers by the column points. Across axes a lower cannot be contained in another lower since that other lower is contained in an upper on its own axis; similarly for uppers. All lower sets and holes have size $8k/14$, less than half the ground size. This proves all required order rules.

We record two more consequences.

* Each upper is the union of the lowers contained in it on its axis. Indeed a row point in it lies in its own lower, a nonneighbor. A column point in it lies in seven lowers, at most one neighboring this upper by absence of four-cycles. Dually, each lower is the intersection of its containing uppers.
* For a point $p$ and its two row axes, the two lower sets specified by its labels meet only in $p$. Their label sum in the common color is zero. Another point in the same block is impossible by the pair rule. A point in the other block would have label sum in $J+J$, which does not include 7. Dually the two holes specified on its column axes meet only in $p$.

Throughout, dual statements follow by replacing sets by complements and reversing the roles of the levels. Indeed this swaps row and column types, replaces $S$ by $-S$, and preserves the graph properties and the singleton-intersection rules (swap the two axes in a lower-hole intersection). The last assertion about two holes also follows directly since $7-J-J$ does not contain 0.

## 4. Inserting a missing set

Include the empty and full sets and all eight levels in $\mathcal F$. Let $X$ be absent. Say that a lower is **full** if contained in $X$, otherwise active. Say an upper is **hit** if its hole meets $X$, otherwise unhit. These definitions are strict on the comparable side since $X$ is absent. A full lower forces its neighbors hit, and forces **all** uppers on every other axis hit. An unhit upper forces all lower sets on other axes active.

Here and below we use the following simple selection rule on any unused axis where all lowers are active. At most seven lowers contain $X$ (look at one point of $X$). If no upper is contained in $X$, each hit upper is incomparable to $X$. Given $b$ distinct hit uppers, $b=2$ or 8, we can put a $V_b$ incomparable to $X$ there by taking a lower incomparable to $X$ avoiding all their neighborhoods. Given just one hit upper we can similarly put a $\Lambda_b$ there. We can also take 29 incomparable lowers incomparable to $X$ instead. Indeed even excluding $7+8\cdot 7$ labels leaves more than enough choices. Each axis has at least one hit upper since every point belongs to a hole on it.

For any row axis of $p\in X$, the seven neighbors of its specified lower are hit. If $X$ is not contained in that lower there are at least eight hits: another row label has at most one common neighbor with it, and a column point outside the lower hits an upper not neighboring it.

### Case I: $X$ is contained in a lower

No lower is full and no upper is contained in $X$. First suppose $|X|\ge 2$. We claim we can choose three distinct axes $i,j,r$ with

* $X\subsetneq L$ on $i$;
* an upper $U$ on $j$ containing $X$;
* at least eight hit uppers on $r$.

Fix $i,L$ with $X\subsetneq L$. Call the other axis in its type pair its partner. Any omitted point $z\in L\setminus X$ gives an upper containing $X$ on the partner: take a hole there containing $z$, which meets $L$ only in $z$ by the intersection rules. If $i$ is row at $z$, either opposite-pair axis can also be used for this upper by the row-column rule.

If $X$ contains all row points of $L$, take $j$ the partner. Either opposite-pair axis has at least $k/14$ hit uppers by the pair rule applied to those row points (the opposite label is a column label). If $X$ contains some but not all row points of $L$, take $j$ in the opposite pair using an omitted row point. Take $r$ the partner: at an included row point the two specified lowers meet only there, so the partner's lower does not contain $X$ and we have eight hits. Finally, if $X$ contains only column points of $L$, take $j$ the partner. At any point of $X$ the opposite pair are row axes; at least one of their specified lowers does not contain $X$ since their intersection is a singleton. This proves the claim.

Use $X$ below $L,U$ for $V_2$. On axis $j$ choose a hit upper $W$ and two lower neighbors of $U$ that are not neighbors of $W$. This is possible since at most one neighbor is shared. These lowers are below $W$, hence cannot contain $X$, and are incomparable to $X$ as none is full. They give a $\Lambda_2$ with $W$ incomparable to the entire first fork. On $i$ use 29 other lowers incomparable to $X$ as isolates. Use the selection rule for $V_8$ on $r$ and $\Lambda_8$ on the remaining axis.

For $X=\{p\}$ take $i,j$ the column axes of $p$. Use **all seven lowers** through $p$ on $i$ and any unhit upper $U$ on $j$ as leaves above $X$ for $V_8$. Put $\Lambda_2$ beside it on $j$ and 29 isolates on $i$ exactly as before. On the two row axes there are seven hits each, enough for $V_2$ on one and $\Lambda_8$ on the other.

The case of $X$ containing an upper follows by duality.

### Case II: $X$ is neither contained in a lower nor contains an upper

Now active lowers and hit uppers are exactly the members of their respective levels incomparable to $X$. Every unhit upper has an active nonneighbor, by the union assertion in §3 and $X\ne U$. Dually every full lower has a hit nonneighbor.

Suppose first that in some axis an active lower $L$ neighbors two hit uppers $W_1,W_2$ and is below an unhit upper $U$. Put $X,L$ below $U$ for $\Lambda_2$. Take a lower neighbor $M$ of $U$ not neighboring $W_1,W_2$ (at most two of the seven are excluded). It is active since $U$ is unhit. Thus $M$ below $W_1,W_2$ gives $V_2$ incomparable to the first fork. On all other axes all lowers are active. Choose $p\in X$; at least one of its row axes is still unused, and has at least eight hits. By the selection rule we can put $V_8$ there, $\Lambda_8$ on another axis, and all 29 isolates on the last one. The second alternative of the propagation lemma works dually.

If neither alternative occurs anywhere, the propagation lemma shows that no axis has both a full lower and an unhit upper. Nor can these occur on different axes. By duality we may therefore assume that **no lower is full**.

Choose $p\in X$. On each of its two row axes every upper must be hit. Indeed, if an unhit upper existed the proof of the propagation lemma (the count for one to seven unhit uppers) would force at least eight unhit uppers. The active lower specified by $p$ has seven hit neighbors, so it would have an unhit nonneighbor, giving the first alternative.

We may now take $X$ itself as an isolate. On its two row axes put $V_2,V_8$ respectively, each with seven more isolates: take any lower as center, the requisite number of upper nonneighbors as leaves, and all seven upper neighbors as isolates. On the other two axes put $\Lambda_2,\Lambda_8$ respectively, each with seven isolates: take any hit upper as center, lower nonneighbors as leaves, and all seven lower neighbors as isolates. These choices give exactly $1+4\cdot7=29$ isolates and all required comparisons and incomparabilities.

Thus every absent set creates an induced copy. This proves saturation and the theorem. $\square$
