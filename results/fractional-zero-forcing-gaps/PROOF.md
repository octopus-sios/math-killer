# A negative answer to Mojallal's Question 6.3

For every integer $t\ge 2$ we construct a connected simple graph $H_t$ of order $64t+3$ with

$$
Z^*(H_t)=Z(H_t)=9t+1,\qquad \operatorname{ft}(H_t)=4t+1.
$$

In particular, $H_2$ has **fractional and integral zero forcing number 19, but only 9 pairwise disjoint forts**. This refutes the proposed half bound in [S. A. Mojallal, *On two open problems concerning fractional zero forcing*, Question 6.3](https://arxiv.org/abs/2612.08785v1). The ratio tends to $4/9$; we make no optimality claim.

A fort is a nonempty vertex set such that no outside vertex has exactly one neighbor in it. As in §2 of the paper, $Z$ is the minimum size of a set hitting all forts, and $Z^*$ is the minimum total weight of a nonnegative vertex weighting giving each fort weight at least one. Equivalently, a forcing set fills the graph by repeatedly letting a filled vertex with just one unfilled neighbor fill that neighbor. Indeed, a fort disjoint from the initial set cannot be entered; conversely, the unfilled vertices at a stall form a fort if nonempty.

The key is a **shared check vertex**. It has zero load in our fractional packing. But if a fort in a disjoint packing is confined to a single block, the check vertex imposes an extra condition on that fort. This prevents a second fort from using a designated gate. Two blocks per gate make the resulting count work even for forts spanning several blocks.

## One block and two local facts

Take $K=G_{3,3}$ from §4 of the paper: a triangle $abc$, additional paths

$$
a-x_1-x_2-x_3-x_4-x_5-c,\qquad b-y_1-y_2-y_3-y_4-y_5-c,
$$

and leaves $p,q$ at $a,b$ respectively. Define the attachment sets

$$
S=\{x_1,x_2,x_4,y_1,y_2,y_4,p,q\}, \qquad C=\{x_3,b,y_4\}.
$$

We use two finite facts:

1. Any two forts of $K$ intersect (also proved in §4 of the paper).
2. Add a vertex $z$ with neighborhood $S$ in $K$, obtaining $K^+$. If $P$ is a fort of $K$ disjoint from a fort $R$ of $K^+$ containing $z$, then $|P\cap C|=1$.

**Proof of fact 1.** Both $\{p,x_1\}$ and $\{q,y_1\}$ are forcing sets: for the first, force $p$ to $a$, proceed from $x_1$ to $c$, force $a$ to $b$, proceed from $c$ to $y_1$, and finish at $q$. Suppose two disjoint forts split these pairs, with $x_1$ in the first fort and $p$ in the second. If $a$ belongs to the second, the forts alternate all the way along the $x$ path (an internal vertex in one fort with its predecessor in the other must have its successor in the other). Hence $c$ belongs to the second. Now $a$ sees $x_1$ in the first but neither $p$ nor $c$, so $b$ belongs to the first. Its leaf $q$ must then belong to the first, putting $y_1$ in the second. Alternation on the $y$ path now puts $c$ in the first, impossible.

Thus $a$ is not in the second fort; nor can it be in the first, by its leaf. As $a,x_1$ are outside the second, the entire $x$ path is outside it by degree two at internal vertices. At $a$ the second fort already has $p$, so it must have $b$. Thus it contains $q$, and $y_1$ is in the first. Alternation along the $y$ path puts $c$ in the second, again impossible.

**Proof of fact 2.** If $a\in P$, then $p\in P$ by the leaf condition in $K$. But then $p$ outside $R$ sees only $z$ in $R$. Hence $a,b\notin P$. If $x_1\notin P$, the whole $x$ path including $c$ is outside $P$ by degree two. At $c$ this excludes $y_5$, so the $y$ path is also outside, and the conditions at $a,b$ exclude both leaves. Thus $x_1,y_1\in P$.

Suppose $x_3\in P$. At $x_2$, the neighbors $x_1,x_3$ are outside $R$ while $z$ is inside, so $x_2\in R$. At $x_3$ this forces $x_4\in R$. Since $x_4\notin P$ and $x_3\in P$, we have $x_5\in P$. At $x_5$ this forces $c\in R$ (note $x_5\notin S$). Now $c$ is outside $P$ and sees $x_5$ but neither $a$ nor $b$ in $P$, so $y_5\in P$. Hence $y_4\in R$ by the condition at $y_5$, giving $y_4\notin P$.

Conversely, if $y_4\notin P$, then $y_3\in P$ (otherwise two adjacent internal vertices outside $P$ would exclude $y_1$). The symmetric argument gives $x_4\notin P$, hence $x_3\in P$. Exactly one of $x_3,y_4$ is therefore in $P$, and $b$ is not, proving the claim.

## Assembly

Start with a path $r-g-s$ and $t$ disjoint paths of the form $l-z-z'-l'$. The $2t$ internal vertices of the latter paths are called gates. Attach two fresh copies of $K$ to **each gate**, making the gate adjacent to $S$ in both copies. Make the same vertex $g$ adjacent to $C$ in **all** $4t$ copies. These are all edges besides the paths and the internal edges of the blocks. The graph is connected, and has $3+4t+15(4t)$ vertices.

## Zero forcing and its fractional relaxation

Start with $r$, all $t$ left leaves $l$, and $p,x_1$ in each block. This costs $9t+1$. Force $g$ and all left gates. At any filled gate, both its blocks can now be completed: in each block force $p$ to $a$, then along the $x$ path from $x_1$ to $c$, then $a$ to $b$, back along the $y$ path from $c$ to $y_1$, and $b$ to $q$. After completing the left blocks each left gate can force the corresponding right gate. Complete the right blocks, force the right leaves, and finally force $s$ from $g$.

For a matching lower bound on $Z^{\ast}$ we give a fractional packing of forts. A packing of total weight $w$ with load at most one at each vertex bounds $Z^{\ast}$ below by $w$, by summing the fractional cover inequalities with the packing weights.

In each block give weight $1/2$ to each of

$$
\begin{aligned}
A&=\{a,x_2,x_4,x_5,p,q\}, &B&=\{b,y_2,y_4,y_5,p,q\},\\
E&=\{x_1,x_3,x_5,c,y_4,y_2,y_1\}, &
O&=\{x_1,x_2,x_4,c,y_5,y_3,y_1\}.
\end{aligned}
$$

Direct substitution gives forts inside $K$. Their intersection sizes with $S$ are $4,4,4,4$ respectively, and with $C$ are $0,2,2,0$, so they remain forts in the assembly.

For each gate give weight $1/2$ to the set consisting of that gate, **both** leaves of its path, and

$$
T=\{a,b,x_3,y_3\}
$$

in each of its two blocks. This is a fort: in either block each vertex of $S$ has a neighbor in $T$ as well as the gate, and among other vertices outside $T$ only $c$ sees $T$, seeing both $a,b$. The opposite gate sees the chosen gate and a leaf, and $g$ sees four vertices. Finally, give weight one to $\{r,s\}$, also a fort.

In each block the four local sets use each member of $T$ once and each other vertex twice. Thus adding the gate fort respects capacity. Each gate has load $1/2$, the path leaves have load one, and $g$ has load zero. The total is $8t+t+1$, proving equality.

## Bounding arbitrary disjoint forts

Taking $A$ in each block and $\{r,s\}$ gives $4t+1$ disjoint forts. For the upper bound fix any disjoint family. Call a fort **plain** if it avoids $g$ and all gates. Its nonempty intersections with blocks are forts of $K$, since the only external neighbors there are absent. By fact 1 at most one plain fort can use a given block.

Call a gate **active** if it belongs to a family member avoiding $g$. If a gate is active, no plain fort can have a nonempty trace on just one of its blocks, with no traces on other blocks and neither $r$ nor $s$ present. Indeed, the block trace $F$ of such a plain fort satisfies $|F\cap C|\ne 1$ because of $g$. The member activating the gate restricts to a fort on this block plus the gate: the gate itself belongs to the restriction and the only other external neighbor of the block, $g$, is absent. This contradicts fact 2 and disjointness.

Distribute credits to family members as follows:

* Each of $r,s$ gives one credit to its owner if present.
* Each active gate gives two credits to the member activating it.
* Each block used by a plain fort gives that fort one credit if its gate is active, two otherwise.

The two blocks and their gate contribute at most four credits together, so at most $8t+2$ credits are distributed. Every member gets at least two:

* One containing $g$ must contain both $r,s$ by the leaf condition. A member avoiding $g$ but containing a gate gets two from that gate.
* A plain fort using two or more blocks gets at least two credits. One using a single block gets two from that block unless the gate is active, in which case the preceding argument forces it to use at least one of $r,s$ as well. This works even if the fort contains leaves of the four-vertex paths, since these are not adjacent to $g$.
* A plain fort using no blocks cannot contain any $l$ or $l'$ since its gate would then see exactly one neighbor in the fort. Nonemptiness and the condition at $g$ force it to be $\{r,s\}$.

Thus the family has at most $4t+1$ members, as claimed.

## Reproduction

Run `python3 verify.py` in this directory. It independently checks fact 1 by enumerating the forts of $K$. For fact 2 it starts the forcing process on $K^+$ from each such fort. The 18 cases not forcing $z$ all meet $C$ exactly once, which suffices since a disjoint fort containing $z$ would prevent forcing it. In addition, it builds the graphs for $t=2,3,10$, checks the forcing sets, half-integral packings and disjoint families, and tests rejection of a corrupted fort. The argument above, not extrapolation from these sample values, proves the family result.

The [Lean 4 proof](../../lean/Conjectures/FractionalZeroForcingGaps.lean) treats the counterexample $t=2$. Its theorem `FractionalZeroForcingGaps.counterexample` checks simplicity and order, proves both minima are 19, exhibits nine disjoint forts, and bounds every disjoint family. It uses the hitting-set and all-forts real cover definitions above. The general formula for all $t$ is proved here in prose.
