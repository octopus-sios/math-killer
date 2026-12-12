# Nonbacktracking Kemeny constants: quadratic error and stability of near-maximizers

Wei Li, Wensheng Sun and Yujun Yang, [Extremal problems for nonbacktracking Kemeny's constant](https://arxiv.org/abs/2612.12817v1), §6, ask for the leading asymptotics and the asymptotically extremal families. Their bounds establish the cubic order. We answer the first sentence of the open problem in §6, not the separate fixed-cyclomatic-number question.

The leading coefficient and the construction are known. In particular, see [Sniper, Agent 11, variational reduction](https://github.com/FlareZ123/sniper/blob/main/problems/nonbacktracking-stationary-hitting/im-results/cubic-growth-coefficient-agent11.md) and [the sharp resistance bound, §5](https://github.com/FlareZ123/sniper/blob/main/problems/nonbacktracking-stationary-hitting/im-results/resistance-density-sharp-agent11.md). That work gives the limit $1/297$, with an $O(n^2)$ error on the lower side using a chain of four-vertex cliques and an $o(n^3)$ error on the upper side.

[Zixuan He, *Extremal Kemeny Times on Simple Graphs for Ordinary and Nonbacktracking Walks*](https://zenodo.org/records/25125313) (12 December 2026) gives a qualitative characterization of asymptotic extremality in terms of two dense cores and the effective resistance between them. Here we prove the **matching quadratic upper error** and a **quantitative characterization by the actual graph structure**: the deficit controls the two dense parts and a chain of four-vertex cliques with separating bridges, and conversely. The proof below derives the estimates independently.

## Result

Graphs are finite, simple, undirected, connected, of minimum degree at least two, and not cycles (the paper's *admissible* graphs). Use $K_E$ for the directed-edge constant and $K_V$ for the vertex first-hitting-time constant, precisely as in the paper. Write $M_E(n),M_V(n)$ for their respective maxima at order $n$. Then

$$
M_E(n) = \frac{n^3}{297}+O(n^2),\qquad M_V(n) = \frac{n^3}{297}+O(n^2).
$$

In fact the following conditions on any sequence of admissible graphs with $n\to\infty$ are equivalent:

1. $K_E/n^3 \to 1/297$.
2. $K_V/n^3 \to 1/297$.
3. There are disjoint sets $A,B$ each of size $(1/3+o(1))n$ and internal edge density $1-o(1)$, with $s\in A$, $t\in B$ each adjacent to all but $o(n)$ vertices of its own set. Outside these sets there are $(1/12+o(1))n$ pairwise disjoint **four-vertex cliques** of the following kind: exactly two edges leave each clique, from distinct vertices, and both are bridges separating $s$ from $t$.

Thus one may take two large cliques and join them by a chain of small cliques with single bridges, using distinct entry and exit vertices in each small clique. For every sufficiently large $n$, take $\lfloor n/12\rfloor$ small cliques and split the remaining vertices as evenly as possible between the two large ones. The criterion allows exceptional vertices and blocks; the bridge requirement concerns the actual graph, not a graph obtained by deleting a small number of edges.

**Rate version.** For any $1\le h=h(n)=o(n)$, being within $O(n^2h)$ of the maximum for either constant is equivalent to the following refinement of condition 3:

* The two sizes are $n/3+O(\sqrt{nh})$.
* Each set is missing $O(nh)$ internal edges, and $s,t$ miss only $O(h)$ vertices of their respective sets.
* The four-vertex cliques with the stated bridges cover all but $O(h)$ vertices outside the two sets.

The qualitative equivalence follows also from this one: a deficit $o(n^3)$ is $O(n^2h)$ for some such $h$, and in condition 3 one can take $h$ to dominate $1$, the squared size errors divided by $n$, the numbers of missing edges divided by $n$, the two vertex errors and the number of uncovered outside vertices, all $o(n)$.

The key is a resistance on the **original vertices**, not on the additive reversibilization of the directed-edge chain. Its sharp cost per connecting vertex is $2/11$. In contrast, long paths of degree-two vertices contribute no resistance in their interiors. We will first explain why the same network works for both hitting-time problems, then find its extremal two-terminal structure. Finally we contract regions of high degree to trade off resistance against stationary mass.

## 1. Both constants from one network

Write $d_x$ for degrees and $D=\sum_x d_x=2|E|$. Give each edge $xy$ resistance

$$
r_{xy}=1-\frac1{d_x}-\frac1{d_y}.
$$

Write $R(x,y)$ for effective resistance. We show, uniformly over admissible graphs, that **either** constant satisfies

$$
K=\frac{1}{2D}\sum_{x,y}d_x d_y R(x,y)+O(D). \tag{1}
$$

Here and below, currents are antisymmetric, divergence is the outgoing sum, and the energy $\sum_{xy\in E}r_{xy}J_{xy}^2$ of a flow $J$ counts each undirected edge once. For a zero-sum injection $b$, let $J$ have divergence $b$ and potential $v$ with $r_{xy}J_{xy}=v_x-v_y$. These equations apply also to zero resistances: contract the components of zero edges, solve on the connected positive-resistance quotient by the Laplacian (positive definite modulo constants), and balance the remaining divergences within each component using a spanning tree. The potential is unique modulo constants. Summation by parts gives
$\sum_{xy\in E}(v_x-v_y)F_{xy}=\sum_x v_x\operatorname{div}F(x)$,
using any one orientation per edge. Thus $J$ minimizes energy, by orthogonality to every circulation. For injection $\delta_s-\delta_t$, the energy equals $v_s-v_t=R(s,t)$. We can choose this unit current with absolute values at most one: among energy minimizers cancel any directed cycles of positive current (necessarily on zero edges), leaving a flow decomposable into paths of total weight one. We set $R(s,s)=0$ and use the zero flow when the terminals coincide.

Let $P$ act on functions of directed edges (arcs) by the nonbacktracking rule: from $xy$ take $yz$ uniformly over $z\sim y$, $z\ne x$. It is doubly stochastic, by counting predecessors. It is also irreducible (Li–Sun–Yang, §2). Indeed at any vertex of degree at least three, its incoming and outgoing arcs are connected by transitions ignoring direction: these give a complete bipartite graph minus a perfect matching. Such a vertex exists, and this connectivity spreads across the graph since, once both orientations of $xy$ are reached, so are both orientations of $yz$ for any $z\ne x$ adjacent to $y$ (use $xy\to yz$ and $zy\to yx$). A finite doubly stochastic chain with weakly connected transitions is irreducible, since any closed class also has no incoming transitions from outside.

Fix $t$. Use as target either a single arc $at$ or the set of all arcs entering $t$. Let $\theta_{xy}$ be the mean time from arc $xy$ to the target, zero on target. These times are finite by irreducibility. By first-step analysis and double stochasticity,

$$
g=(I-P)\theta=\mathbf 1-D\nu
$$

for a probability distribution $\nu$ supported on target: $g=1$ off target, $g\le 0$ on target, and $\sum g=0$.

Put $h_x=d_x^{-1}\sum_{y\sim x}\theta_{xy}$, $q_x=1-1/d_x$, $u_x=h_x+q_x$ and $I_{xy}=\theta_{yx}-\theta_{xy}$. Summing $g_{yx}$ over $y\sim x$ gives
$\operatorname{div} I(x)=d_x-D\mathbf 1_{x=t}$.
The individual equations $(d_y-1)g_{xy}=(d_y-1)\theta_{xy}-d_y h_y+\theta_{yx}$ give
$\theta_{xy}=h_y-I_{xy}/d_y+q_y g_{xy}$.
Subtracting the two orientations yields

$$
r_{xy} I_{xy}=u_x-u_y+e_{xy},\qquad
e_{xy}=D(q_y\nu_{xy}-q_x\nu_{yx}),\qquad
\sum_{xy\in E}|e_{xy}|\le D.
$$

Use the electrical solution $J,v$ for the same divergence $d-D\delta_t$. Pair the difference of the equations with a unit electrical current $F$ from $x$ to $t$, chosen with absolute values at most one. Since $I-J$ is a circulation and $r F$ a potential difference, $\sum_{ab\in E}r_{ab} F_{ab}(I_{ab}-J_{ab})=0$ by summation by parts. Hence

$$
|(u_x-u_t)-(v_x-v_t)|=\left|\sum_{ab\in E}F_{ab} e_{ab}\right|\le D.
$$

It remains important to bound $h_t$, even for an arc target. For the set target all incoming times at $t$ vanish, so $d_t h_t=D-d_t$. For the single arc $at$, let $C=I-J$. Pairing the difference equations with $C$ gives

$$
\sum_{xy\in E}r_{xy} C_{xy}^2=Dq_t C_{at}.
$$

The left side is at least $C_{at}^2/6$. Indeed a positive resistance is at least $1/6$; if $r_{at}=0$, follow the degree-two chain until an edge of positive resistance, which exists by connectedness and exclusion of cycles. The absolute circulation is unchanged along the chain. Consequently $|C_{at}|\le 6D$. Choose $J$ by superposing $d_x$ times unit currents from $x$ to $t$, so $|J_{at}|\le D$. Since $\theta_{at}=0$, we have $\theta_{ta}=I_{at}$ and
$h_t=I_{at}/d_t+q_t(D-1)=O(D)$.

Thus $h_x=v_x-v_t+O(D)$ in both cases. This suffices pointwise: by the double-average formula of Li–Sun–Yang, §2, the arc constant averages the $h_x$ with weights $d_x/D$ for each target, then averages over uniform target arcs, whose heads have weights $d_t/D$. For vertices the hitting time is $1+h_x$ for $x\ne t$ by the uniform first step, and zero at $t$; both endpoints have these same degree weights. Finally superposition and reciprocity give

$$
v_x-v_t=\frac12\sum_z d_z
\big(R(x,t)+R(z,t)-R(x,z)\big).
$$

Indeed the parenthesis divided by two is the energy inner product of unit currents from $x,z$ to $t$, by expanding the energy of their difference (an electrical current from $x$ to $z$). On averaging over $x,t$ the last two resistance terms cancel after summation over $z$ (all three vertex weights are proportional to degree). This proves (1).

## 2. A sharp resistance bound and its near-equality case

We will also need the bound on simplified quotients. In this section only, allow **every** connected simple graph on $N$ vertices, and replace degrees below two by two in the resistance formula. Work in units of $11$ times the resistance: at each vertex assign the half-edge cost

$$
c(d)=\frac{11}{2}-\frac{11}{d},\qquad d\ge 2.
$$

Thus the scaled energy of a flow is the sum over vertices of $c(d)$ times the sum of squares on incident edges. We prove that for distinct $s,t$,

$$
11 R(s,t)\le 2N. \tag{2}
$$

More precisely, put $\Delta=2N-11R(s,t)$. There is an **absolute** $C\ge 1$ such that all but at most $C\Delta$ vertices belong to a collection of disjoint four-vertex cliques of the kind in condition 3, not containing $s,t$ and with the two exterior bridges separating $s,t$.

### A two-connected block

Let a simple two-connected graph (connected even after deletion of any one vertex) have $k\ge3$ vertices and distinct poles $u,v$. Add one external stub at each pole, increasing its degree by one and charging the pole for the stub with unit flow. Thus, for a unit flow through the block from $u$ to $v$, the cost includes $c(d)$ at each pole **in addition** to the charge on the internal edges. Write $L$ for this total, and $z$ for the number of poles of degree two *before* adding stubs.

We claim that there is a flow (a convex combination of simple paths) with

$$
L+z/12\le 2k, \tag{3}
$$

with slack at least $\eta k$ for an absolute $\eta>0$ unless the block is $K_4$.

There is a cycle containing both poles. For adjacent poles, connect another neighbor of $u$ to $v$ avoiding $u$. Otherwise, by induction on distance, there is a cycle through $u$ and the predecessor of $v$ on a shortest path from $u$. If it misses $v$, join $v$ to that cycle by the edge to its predecessor and by a path avoiding the predecessor, stopping at its first hit of the cycle. Use these two paths and the arc of the cycle between their ends that contains $u$ (possibly as endpoint).

Take a shortest cycle containing both poles. Its two paths have $p\le q$ internal vertices, $m=p+q\ge1$. Locally in this block argument write $h=k-m-2$ for the number of vertices outside the cycle. First send half the flow on each path. The cost is

$$
L=\frac32(c(d_u)+c(d_v))+
\frac12\sum_{\text{internal cycle vertices }x} c(d_x).
$$

Suppose $m\ge3$. There are no chords on a single path since they would shorten the cycle. In particular poles have no chords. All chords go between the two interiors, and there are at most $3m/2-2$ of them. To see this when $p\ge1$, index both interiors from $u$ towards $v$. Chords $(i,j)$ and $(i',j')$ with $i<i'$ and $j>j'$ require

$$
(i'-i)+(j-j')\le 2:
$$

otherwise use one path going from the first interior at $i$ to the second at $j$, the other from the second at $j'$ to the first at $i'$, omitting the intervening segments and obtaining a shorter cycle through both poles. Thus each index sum from $2$ to $m$ occurs at most twice. If doubled, the two positions are $(i,j),(i+1,j-1)$ and the next sum can occur only at $(i+1,j)$ (every other position would violate the inequality with one of these two). Neither extreme sum can double. This gives at most $\lfloor(m-2)/2\rfloor$ doubles. If $p=0$ there are no chords.

An outside vertex touches at most three vertices on each path, since two neighbors more than two steps apart allow a shortcut. It cannot touch both poles, as $q\ge2$ and the longer path could be replaced by two edges. If it touches a pole, at most four of its neighbors are internal cycle vertices. Let $a,b$ count the outside neighbors of the two poles and $T=a+b\le h$. Then $d_u=3+a$, $d_v=3+b$ and the internal cycle degrees sum to at most

$$
2m+2(3m/2-2)+6h-2T=5m-4+6h-2T.
$$

For integer $d\ge2$,

$$
\frac12 c(d)\le\frac{11}{15}+\frac{11}{60}d
$$

by $(d-5)(d-6)\ge0$. At each pole the first outside neighbor increases the path-flow charge by $11/8$, and each further one by at most $33/40$. With $f=2-z$ poles having outside neighbors, it follows that

$$
\begin{aligned}
L+z/12-2k
&\le \frac{23}{30}-\frac{7m}{20}-\frac{9h}{10}
 -\frac{11T}{30}+\frac{11 f}{8}+\frac{33(T-f)}{40}+\frac{2-f}{12}\\
&= \frac{14}{15}-\frac{7m}{20}+\frac{f}{40}
 -\frac{9(h-T)}{10}-\frac{53(T-f)}{120}.
\end{aligned}
$$

This is at most $-1/15$ and the slack grows at least linearly in $k$ for large $k$, since $f\le2$.

Now suppose $m=1,2$.

* If no outside vertex touches both poles, the poles have at most $h$ extra neighbors in total, and internal cycle degrees are at most $k-1$. Thus the same half-flow has
  $L\le 11/2+(11/8)h+(m/2)c(m+1+h)$.
  For $h=0$ this is $11/2$ or $22/3$, respectively. For $h=1$ it is $187/24$ or $77/8$. Even adding $1/6$ gives strict slack in each case. Each further increase of $h$ adds at most $11/8+11/20<2$ (using $c(d+1)-c(d)=\frac{11}{d(d+1)}$).
* If an outside vertex touches both poles, then $q=1$ and $z=0$. For $m=2$ take three paths of length two, with one third on each. The poles cannot be adjacent (else a triangle works), so even with the stubs all degrees are at most $k-1$. This gives
  $L\le (10/3)c(k-1)$.
  For $m=1$ send one half on the direct edge and one quarter on each of two paths of length two. Then
  $L\le (11/4)c(k)+(1/4)c(k-1)$.
  For $k\ge5$ both bounds are strictly below $2k$: at $k=5$ they are $55/6$ and $781/80$ respectively, and their successive increases are at most $(10/3)(11/20)<2$ by the same difference formula.
* The remaining case is $k=4$, $m=1$ with a common outside neighbor. Send $5/11$ directly and $3/11$ on each two-edge path. The cost is at most
  $2c(4)(1+43/121)+4c(3)(9/121)=8$,
  strictly less if the two intermediate vertices are not adjacent. In $K_4$ this is the minimum: the two intermediate potentials can be set equal, and the direct and two-step voltage drops agree since
  $5\cdot 2c(4)=3(2c(4)+2c(3))$.

This proves (3), including uniform proportional slack by the large $k$ bounds and strictness in the finitely many remaining nonexceptional cases.

### Putting the blocks together

Decompose the connected graph into two-connected blocks and single bridges. For clarity, one can recursively split at any cut vertex, taking each component after deletion together with the cut vertex as a separate graph. This partitions the edges, ending with two-connected pieces or single edges. The incidence graph of all vertices and final pieces is a tree: each unsplit piece gives a star, and at each split the trees glue at the cut vertex alone. In particular every single-edge piece is a bridge, and the pieces are induced.

Follow the tree route from $s$ to $t$, retaining every vertex in each piece (block) on the route. Call their union the core. Each outside component attaches to only one core vertex by the tree property, so if $j_x$ counts neighbors off the core, $\sum_{x\text{ in core}} j_x$ is at most the number of outside vertices.

Send a unit along the route, using (3) in each non-bridge block with the two route vertices as poles. Add fictitious external unit stubs at $s,t$; the extra charges and increased degrees can only overestimate the genuine cost. For now omit outside components.

* A bridge requires only its half-edge charges at the endpoints. Where a pole abuts a bridge or a terminal stub this is already included in (3). A core vertex not in a non-bridge block has two bridge or stub incidences and costs zero at degree two.
* At a vertex shared by two consecutive non-bridge blocks, let $a,b\ge2$ be the two internal degrees. Replace the two pole charges with stubs by the actual charge at degree $a+b$ without stubs. The sum of squares of incident currents in either block is at most one since it is a path mixture at a pole. Thus the savings are at least
  $2c(a+1)+2c(b+1)-2c(a+b)$,
  as increasing the cost coefficient applies to at most one unit of squares per side. This expression is increasing in both arguments since the differences $c(d+1)-c(d)$ decrease. At $(2,2)$ it is $11/6$, which together with the two $1/12$ reserves in (3) saves two. Otherwise the savings alone are at least the value at $(2,3)$, namely $77/30>2$.

Thus every vertex counted twice in the block budgets saves at least its duplicate allowance of two. Now restore the outside neighbors, carrying no current there. At a core vertex in a non-bridge block the current squares sum to at most two (including stubs; a mixture of simple paths has this property by convexity), and the starting degree is at least three. Each added neighbor therefore increases cost by at most $2(c(4)-c(3))=11/6<2$. At a vertex with just two bridge or stub incidences the entire final cost is

$$
2c(2+j_x)=11j_x/(2+j_x)<2(1+j_x),
$$

with proportional slack since $2j_x^2-5j_x+4>0$ and the cost is bounded. These estimates prove (2).

We spell out the slack accounting. Put $b_0$ equal to the total orders of all non-bridge route blocks other than $K_4$, and $b_1$ equal to the number of junctions between two $K_4$ route blocks. If $b_2$ is the number of core vertices in no non-bridge block and $b_3$ the number of outside vertices, the above proof gives

$$
\Delta\ge c_0(b_0+b_1+b_2+b_3)+c(d_s^{\ast})+c(d_t^{\ast})
$$

for some absolute $c_0>0$, where $d_x^{\ast}$ is the degree after including the terminal stubs and restoring outside neighbors. Indeed, (3) gives the $b_0$ slack, and the strict savings at $(3,3)$ give the $b_1$ slack. For $b_2,b_3$ use the proportional slack just shown, at least $1/6$ saved for each outside vertex charged at a non-bridge block, and two units per remaining uncharged outside vertex. The last two charges in the display are saved when deleting the fictitious stubs, before even decreasing the degrees.

Discard the $K_4$ route blocks meeting another non-bridge route block, incident to any outside component, or containing a terminal. The first two reasons cost $O(b_0+b_1+b_3)$ blocks since at most two route blocks meet at a vertex. Each terminal in such a clique has $d_x^{\ast}\ge4$, so the stub savings also pay for discards at terminals up to an absolute factor. The remaining $K_4$ blocks are disjoint and have exactly the required two bridges by the route description. They therefore leave at most $C\Delta$ vertices uncovered, as claimed.

Conversely, if there are $\ell$ disjoint such cliques not containing $s,t$, then $11R(s,t)\ge8\ell$. Indeed every unit current crosses both separating bridges of each clique with magnitude one and sends one unit through the clique. The half-edge charges at its four vertices alone cost at least eight by the $K_4$ calculation. Counting only the clique ends of bridges avoids double counting.

## 3. Removing the dense regions from the resistance budget

Fix an absolute $\epsilon>0$ so small that $\epsilon\le1/1000$ and $4C\epsilon\le1/200$, with $C$ from Section 2. All implicit constants may depend on this fixed choice. Among vertices of degree at least $\epsilon n$, choose a maximal set of centers with pairwise graph distances at least three. There are at most $1/\epsilon$ centers since their closed neighborhoods are disjoint. The radius-two balls about them contain all vertices of degree at least $\epsilon n$ by maximality. Merge balls transitively whenever they meet **or have an edge between them**, obtaining disjoint sets $A_1,\ldots,A_p$ with no edges from one to another. Each has size at least $\epsilon n$, and their diameters sum to $O(1)$ by following chains of merged balls. Write $W$ for the remaining vertices, all of degree below $\epsilon n$. Set

$$
k_i=|A_i|,\quad T=\sum_i k_i,\qquad
w_i=2|E(G[A_i])|\le k_i^2,\quad S=\sum_i w_i.
$$

Contract each $A_i$ to one vertex, dropping loops and merging parallel edges. Let $Q$ be this connected simple graph, of order $N=n-T+p$, and use the degree convention of (2) for $Q$. For any $s,t$ in the original graph and their images $s',t'$ we have

$$
R_G(s,t)\le R_Q(s',t')+O(1). \tag{4}
$$

To see this take a unit electrical potential $V$ (for one unit of current) from $s$ to $t$, and put $R=R_G(s,t)$. We may take $s\ne t$. Its drop across any edge is at most one by the unit current bound. On the real line form the union of the intervals

$$
[\min_{A_i}V-2,\ \max_{A_i}V+2].
$$

Their total length is $O(1)$. Flatten the potential across these intervals: replace $V$ by $\phi(V)$ where $\phi(b)-\phi(a)$ for $a\le b$ is the length of $[a,b]$ outside the union (set $\phi(0)=0$). This descends to a function on $Q$ losing at most $O(1)$ of the terminal difference. Its drop is zero on edges incident to a contracted vertex or to any neighbor thereof. Indeed, the potentials at a set and up to two steps away are all in its interval. Every other edge has both degrees unchanged, since simplification changes degrees only at the contracted vertices and their neighbors. Thus drops vanish on zero-resistance edges of $Q$, and the sum of squared drops divided by resistance over positive edges of $Q$ is at most $R$, the original energy. Pairing with a unit electrical current in $Q$ and applying Cauchy–Schwarz gives

$$
R-O(1)\le\sqrt{R R_Q(s',t')}\le (R+R_Q(s',t'))/2
$$

(also valid if the images coincide). This proves (4). In particular all within-set resistances are $O(1)$.

### Controlling the volume outside the sets

Suppose $p\ge2$ and let $s',t'$ be two distinct contracted vertices of $Q$ maximizing $R_Q$ among such pairs. Put $\Delta=2N-11 R_Q(s',t')$ as in Section 2. Then in $G$ all but at most

$$
C\Delta+O(1)
$$

vertices of $W$ are covered by disjoint four-vertex cliques in $W$ with exactly the two required bridges separating any representatives of $s',t'$.

In fact take the cliques given by Section 2 in $Q$ and discard any containing a contracted vertex. Also discard cliques with a bridge to a contracted vertex. This costs $O(p)$ cliques in total: each contracted vertex is incident to at most two bridges separating $s'$ from $t'$, since they must lie on every simple path between those terminals. Every remaining clique has exactly the same exterior edges in $G$, since neither end was contracted. Its bridges still separate the representatives, as any bypass would project to a walk avoiding the corresponding edge in $Q$.

Thus, counting edges not internal to the $A_i$, we have

$$
D-S\le 2\sum_{x\in W} d_x\le 2C\epsilon n\Delta+O(n). \tag{5}
$$

Here we used degree at most four on the retained cliques. We will absorb the term involving $\Delta$ using the loss in resistance. For any $p$, we also have the crude $D-S\le 2\epsilon n^2$.

## 4. Maximizing and reading off the structure

Define $F=(S^2-\sum_i w_i^2)/(2S)$ if $S>0$, and $F=0$ otherwise. We first show that if $F<n^2/100$, we stay away from the optimum. For each vertex $x$, let $b_x$ count the incidences at $x$ internal to some $A_i$, so that $\sum b_x=S$. In (1), replacing $d_xd_y$ by $b_x b_y$ in the sum costs at most

$$
\frac{2n}{11}\frac{D^2-S^2}{2D}\le \frac{2n}{11}(D-S),
$$

by (2). The within-set terms now contribute $O(n^2)$ by (4), and the between-set terms are bounded by $F$ times the maximum resistance between different sets since $D\ge S$ (take this term as zero for $p\le 1$). Thus when $F<n^2/100$, (2) and the crude bound give

$$
K\le \frac{2}{11}(1/100+2\epsilon)n^3+O(n^2),
$$

with leading coefficient strictly below $1/297$.

Otherwise $F\ge n^2/100$ and $p\ge2$. By (4), $R_Q(s',t')+O(1)$ bounds the between-set resistances. Using (5) and $F\le n^2$, we get

$$
\begin{aligned}
K&\le \frac{2(n-T)-\Delta}{11}F
+\frac{4C\epsilon}{11}n^2\Delta+O(n^2)\\
&\le \frac{2}{11}(n-T)F-\frac{n^2}{2200}\Delta+O(n^2).
\end{aligned}\tag{6}
$$

Write $U=\sum_i\sqrt{w_i}\le T$. Hölder gives $S^3\le U^2\sum_i w_i^2$, so

$$
F
\le \frac S2\left(1-\frac{S}{U^2}\right)
\le \frac{U^2}{8}\le\frac{T^2}{8}.
$$

Now $(n-T)T^2$ is maximized at $T=2n/3$, with value $4n^3/27$, giving the upper bound $K\le n^3/297+O(n^2)$.

### Necessity

Suppose $K\ge n^3/297-O(n^2h)$, where $1\le h=o(n)$. Then (6) applies eventually and $\Delta=O(h)$. All bounds in the maximization are asymptotically tight, so

$$
T/n\to2/3,\quad U/T\to1,\qquad S/U^2\to1/2,\qquad
\sum_i w_i^2/U^4\to1/8.
$$

In detail, $(n-T)T^2/n^3$ must tend to its unique maximum $4/27$, so $T/n\to 2/3$ and $F/T^2\to1/8$. Thus $U/T\to 1$ and the middle quadratic bound forces $S/U^2\to1/2$. Solving for $\sum_i w_i^2$ from $F$ gives the last limit.

For $x_i=\sqrt{w_i}/U$ we have $\sum x_i=1$ and

$$
\sum_i x_i(x_i-1/2)^2(x_i+1)
=\sum_i x_i^4-\frac34\sum_i x_i^2+\frac14\to0.
$$

But $T-U=o(n)$ and every $k_i\ge\epsilon n$, so every $x_i$ is eventually at least $\epsilon/2$. Consequently all $x_i$ are uniformly $1/2+o(1)$, and $p=2$ eventually. Name the two sets $A,B$ and take $s,t$ of maximum internal degree in them, respectively. Their images in $Q$ must be the maximizing pair, so the transfer in Section 3 covers all but $O(h)$ vertices of $W$ by the required cliques.

For the sizes and edge counts use the identities

$$
\begin{aligned}
4n^3/27-(n-T)T^2&=(T-2n/3)^2(T+n/3),\\
\frac{(u+v)^2}{8}-\frac{u^2v^2}{u^2+v^2}
&=\frac{(u-v)^2(u^2+4uv+v^2)}{8(u^2+v^2)}.
\end{aligned}
$$

The first gives $T=2n/3+O(\sqrt{nh})$, since the left side is $O(n^2h)$ by (6). Also $T^2/8-F=O(nh)$ since $n-T\sim n/3$. Thus $T-U=O(h)$, and the second identity with $u=\sqrt{w_1}$, $v=\sqrt{w_2}$ gives $|u-v|=O(\sqrt{nh})$ since its left side is $U^2/8-F$. As $0\le k_i-\sqrt{w_i}\le T-U$, both sizes have the claimed precision and $k_i^2-w_i=O(nh)$. Hence each set is missing $O(nh)$ edges and the maximum internal degrees are within $O(h)$ of the sizes by averaging.

### Sufficiency

Suppose we have the refined structure with sizes $a,b$ and $\ell$ cliques. Take $x\in A$ equal or adjacent to $s$ and $y\in B$ equal or adjacent to $t$. All the indicated bridges still separate $x$ and $y$, since neither $xs$ nor $yt$ can be one of them. Hence by Section 2,

$$
R_G(x,y)\ge (8/11)\ell=(2/11)(n-a-b)-O(h).
$$

No edge can connect the two allowed endpoint sets: such an edge could not be one of the indicated separating bridges and would bypass them. The small cliques use all but $O(h)$ vertices outside $A,B$ and have bounded degrees. The excluded vertices in $A,B$ and uncovered outside vertices together have only $O(nh)$ incidences. Thus the two allowed endpoint sets have degree sums $a^2+O(nh), b^2+O(nh)$ respectively, and $D=a^2+b^2+O(nh)$. Keeping just these cross pairs in both orders in (1) gives

$$
K\ge\frac{2}{11}(n-a-b)\frac{a^2b^2}{a^2+b^2}-O(n^2h)
=\frac{n^3}{297}-O(n^2h),
$$

by the two identities above with $T=a+b$, $u=a$, $v=b$. In particular the refined structure is sufficient. Taking the construction from the start with $h=1$ gives the matching lower bound for both maxima. This proves the rate version and hence all assertions.
