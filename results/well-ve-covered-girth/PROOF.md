# Girth eight is impossible for well-ve-covered graphs of minimum degree two

**Theorem.** No finite connected simple graph of minimum degree at least two and girth eight is well-ve-covered.

This proves Conjecture 5.5 of [Büyükçolak and Kuenzel, *Girth Bounds for Well-ve-Covered Graphs*](https://arxiv.org/abs/2612.08962). Together with their theorems this leaves only the nine-cycle above girth seven under the same connectivity and minimum degree assumptions. The separate girth-seven question with minimum degree at least three is not addressed here.

**Prior-art & independent-discovery note (2026-12-12).** Following Büyükçolak and Kuenzel's preprint ([arXiv:2612.08962v1](https://arxiv.org/abs/2612.08962v1), December 5, 2026), an earlier autonomous-research repository ([`FlareZ123/sniper`](https://github.com/FlareZ123/sniper), `problems/well-ve-covered-girth`) recorded an analytic proof of Conjecture 5.5 on December 9, 2026 (commit `c12fb55100`) and a partial Lean 4 formalization of the graph-exchange step relative to three unformalized source lemmas (Proposition 3.4, Lemma 3.5, and Lemma 3.8) on December 10, 2026 (commit `1bfdf32262`, not audited here). The December 12, 2026 proof below was derived independently and provides an end-to-end Mathlib `SimpleGraph` Lean 4 formalization (`WellVeGirth.no_girth_eight`) proving Proposition 3.4 and Lemma 3.5 from scratch with no assumed source lemmas.

The main step is to force a nine-cycle through three prescribed stars by an exchange that **saves** a vertex. There is then no need for the matching of fourth-layer edges used for girth nine in the paper. We handle an extra possible obstruction at girth eight by showing it would itself give a triangle of three small stars.

## Setup and efficient domination

A set $S$ ve-dominates an edge if a vertex of $S$ belongs to the closed neighborhood of either endpoint. Equivalently, one endpoint has a neighbor in $S$, since an endpoint in $S$ is a neighbor of the other endpoint. Thus $S$ ve-dominates the graph iff the vertices outside $N[S]$ are independent. For independent $S$, call a neighbor $p$ of $s\in S$ **private** if $N(p)\cap S=\{s\}$. An independent ve-dominating set is inclusion-minimal iff each of its members has a private neighbor: the edge $sp$ witnesses necessity of $s$, and without such a neighbor deleting $s$ would not change the open neighborhood of the set.

Suppose $G$ is a counterexample. All minimal independent ve-dominating sets have some common size $m$, so every independent ve-dominating set has size at least $m$. We need the following facts from Proposition 3.4 and Lemma 3.5 of the paper:

1. There exists an independent dominating set of size $m$.
2. Every independent dominating set of size at most $m$ is efficient: its closed neighborhoods partition the vertices.

Here is a self-contained derivation, combining two cases of the paper's argument. Call a minimal independent ve-dominating set $S$ **best** if it maximizes $|N[S]|$ among such sets. These sets exist by taking a maximal independent set and pruning it. Write $Z=V(G)\setminus N[S]$ and let $E_v$ be the set of private neighbors of $v\in S$. Each $E_v$ is nonempty. Call a private neighbor active if it has a neighbor in $Z$.

If $E_d=\{t\}$, swapping $d$ for $t$ preserves independence and can only increase the closed neighborhood. The new set therefore ve-dominates, and it is minimal since it has size $m$. By bestness the closed neighborhood is unchanged, so $t$ is not active.

Suppose there is an active $p\in E_v$ for a best set. Choose such an instance minimizing $|E_v|$ over all best sets and such $v$. Pick $q\in E_v\setminus\{p\}$, possible by the singleton observation. No singleton $E_d=\{t\}$ for $d\ne v$ can have $t$ adjacent to $q$. Indeed the swap just described would keep $Z$ fixed and remove $q$ from $E_v$ without losing $p$ (a four-cycle) or gaining any new private neighbor $s$ (the five-cycle $vsdtqv$). This contradicts the choice of $v$.

For each active $i\in E_v\setminus\{q\}$ choose one neighbor in $Z$, and collect these neighbors in $X$. Then $1\le |X|<|E_v|$. Replace $v$ by $\{q\}\cup X$. The result is independent: $q$ cannot see a chosen neighbor of another private neighbor by the four-cycle exclusion. It ve-dominates: $v$ is dominated and any newly undominated vertices are inactive private neighbors of $v$, independent by triangle-freeness and with no edges to $Z$.

Each new member has a private neighbor: $v$ for $q$, and the corresponding $i$ for each chosen vertex (four-cycles are excluded and $E_v$ is independent). If some other $d\in S$ loses all its private neighbors, every member of $E_d$ sees $\{q\}\cup X$. It cannot be a singleton, by the two singleton observations. Each new member sees at most one member of $E_d$ by absence of four-cycles. If $q$ sees $s\in E_d$, some other $t\in E_d$ sees $z\in X$ chosen for $i$, yielding the forbidden seven-cycle $vqsdtziv$. Thus $X$ alone hits $E_d$, making its members active and giving $|E_d|\le |X|<|E_v|$, again impossible. This would give a minimal independent ve-dominating set larger than $m$. So no private neighbor is active.

Finally no $x$ has two or more neighbors in $S$. Otherwise replace all its neighbors in $S$ by $x$. This gives a smaller independent set. The only newly undominated vertices are private neighbors of removed vertices: two of the removed vertices have no common neighbor besides $x$ by absence of four-cycles. These private neighbors are inactive and independent (an edge would give a triangle or five-cycle through the removed vertices). Hence the set still ve-dominates, impossible. Now $Z$ is empty: a neighbor of any $z\in Z$ would have exactly one neighbor in $S$, making it active. This proves both facts, since any independent dominating set of size at most $m$ has size $m$, is minimal for ve-domination, and is best.

## Links and the two exchanges

Fix an efficient dominating set $D$ of size $m$. Call its vertices **centers** and the neighbors of $d\in D$ its **ports**. A center is **low** if it has degree two. Each port has at least one neighbor other than its center, necessarily a port of a different star. A **link** from $d$ to $e$ is a path $daxe$ with ports $a,x$. At most one link joins any pair of centers: two would form a four- or six-cycle. A **triangle** of centers means three pairwise linked centers. The two links at each center then use distinct ports, since otherwise the triangle would expand to a closed odd walk of length at most seven. Any such walk contains an odd cycle of length at most seven. Thus a triangle expands to a nine-cycle.

Take a center $d$, distinct ports $a,b$, and links $daxe,dbyf$. The centers $d,e,f$ are distinct. If $e,f$ are linked, denote the link by $ezwf$.

**Saving a vertex.** If $d$ is low, the link $ezwf$ must exist. Otherwise replace $d,e,f$ in $D$ by $x,y$. The set is independent. Both ports of $d$ are dominated, as are $e,f$. Any undominated vertices besides $d$ are ports of $e,f$, with no edges among them by hypothesis and triangle-freeness. This smaller set ve-dominates, impossible.

**Adding a vertex.** Take ports $z$ of $e$ and $t$ of $f$ different from $x,y$, respectively. If the link $ezwf$ exists, use its port $z$ and require $t\ne w$. Replace $d,e,f$ by

$$
T=\{a,b,z,t\}.
$$

The result is independent by uniqueness of links, and ve-dominates: all three removed centers are dominated, and every link between their stars has an endpoint in $T$. The new members have private neighbors $x,y,e,f$, respectively. Indeed $x$ cannot see $t$ (a seven-cycle via $f,y,b,d,a$), nor $y$ see $z$; the other exclusions follow from the star partition, uniqueness of links and triangle-freeness.

Some remaining center $h$ must lose all its private neighbors, since the new size is $m+1$. Thus every port of $h$ sees $T$. Together $a,z$ see at most one such port: each sees at most one by the four-cycle exclusion, and contacts to different ports would close the path $axez$ into a seven-cycle. Likewise for $b,t$. Hence $h$ is low and **bridges** a pair, one from each group: its two distinct ports $u,v$ give a path $iuhvj$ between the pair $i,j$. The pair cannot be $a,b$ by uniqueness of the link from $d$ to $h$. When $ezwf$ exists it cannot be $z,t$ either, by the length-three path $zwft$. In that case the only possibilities are

$$
(a,t)\qquad\text{or}\qquad(z,b).
$$

If all centers were high (degree at least three), the adding exchange could always be performed, contradicting the low center it produces. Start therefore with a low $d$. The saving exchange forces a triangle. If $f$ is high, take any third port $t$ of $f$ and apply the adding exchange. Either bridge gives a low center $h$ linked to $d$, forming a triangle with $d$ and one of $e,f$. If $f$ is low already, the original triangle has two low centers. Thus after relabeling we have a triangle

$$
d\,a\,x\,e\,z\,w\,f\,y\,b\,d
$$

with $d,e$ low.

## A rotation and the last obstruction

We use a simultaneous rotation in the spirit of the paper's girth-nine argument. Suppose $d$ is low, with ports $a,b$ and link $dbyf$, and **every** port $t\ne y$ of $f$ has a bridge

$$
a\,u_t\,h_t\,v_t\,t
$$

through a low center $h_t$. Then **$y$ has degree two**.

To see this, choose one bridge for each $t$. The centers $h_t$ are different from $d,f$ by triangle-freeness and from one another by uniqueness of the link to $f$. Replace $d,f$ and the $h_t$ in $D$ by $a,y$ and the $v_t$, respectively. The new set is independent. Indeed any edge from $a$ or $y$ to $v_t$, or from $a$ to $y$, would give a second link between two centers. An edge between two $v_t$ would give a closed walk of length seven via $a$. The set dominates: $b$ sees $y$, every $t\ne y$ sees $v_t$, and every $u_t$ sees $a$. The size is unchanged, so the set is efficient. Any extra neighbor of $y$ outside the replaced stars would now be dominated twice. Within the stars the only possible neighbors are $b,f$, by uniqueness of links and triangle-freeness. This proves the assertion.

If all three centers of a triangle are low, the rotation applies with just the single bridge $axezw$ to $w$. Permuting the three centers gives degree two for all six ports. Thus the nine-cycle is a whole component, contradicting connectivity and girth eight.

In the triangle with $d,e$ low, $f$ must therefore be high. For each third port $t$ of $f$ (other than $y,w$), apply the adding exchange. A bridge from $z$ to $b$ would make an all-low triangle on $d,e,h$, now excluded. Hence there is a bridge from $a$ to $t$. Together with $axezw$ this supplies every bridge for the rotation, so $y$ has degree two. This conclusion applies to **any** triangle with the first two centers low.

Fix one such third port $t$ and a bridge $auhvt$. The triangle on $h,d,f$ with links $huad,dbyf,hvtf$ gives degree two for $t$ by that same conclusion. But interchanging $d,e$ in the original triangle also forces a bridge from $x$ to $t$. Its port at $t$ has to be $v$ since $t$ has only the neighbors $f,v$ and $f$ is a center. Its center must then be $h$, the unique center of $v$, and its other port must be $u$. This gives the triangle $axua$, a contradiction.

## Formal verification

[WellVeCoveredGirth.lean](../../lean/Conjectures/WellVeCoveredGirth.lean) proves `WellVeGirth.no_girth_eight` including the efficient-domination step. It uses Mathlib's finite simple graphs, minimum degree and girth (the forest convention of zero rather than infinity does not change equality to eight). `Covers` uses the equivalent open-neighborhood test above, and minimality is inclusion-minimality among all ve-dominating subsets.
