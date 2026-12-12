# The sharp asymptotic constant for degree-monotone paths in complementary graphs

A degree-monotone path is a simple path whose vertex degrees in the ambient graph are weakly increasing or weakly decreasing. Write $mp(G)$ for the maximum **number of vertices** of such a path. Set

$$
S(n)=\min_{|V(G)|=n}\bigl(mp(G)+mp(\overline G)\bigr).
$$

**Theorem.** For every $n\ge 144$,

$$
2\sqrt n\le S(n)\le 2\sqrt n+6n^{1/4}.
$$

In fact one graph and its complement simultaneously have $mp$ at most $\sqrt n+3n^{1/4}$. Thus $S(n)/\sqrt n\to 2$.

[Caro, Lauri and Zarb, *Degree Monotone Paths*](https://arxiv.org/abs/1405.1812v1), Proposition 4.1 and §5, give the lower bound and ask whether it is sharp. Their square-order examples give $\lfloor 5\sqrt n/2\rfloor$. The theorem establishes **asymptotic sharpness** over all orders; it does not determine exact equality on squares or the optimal error term. As in their Nordhaus–Gaddum problem, we range over all finite simple graphs, not just connected ones.

## Lower bound

In each graph separately, order the vertices by increasing degree, breaking ties arbitrarily. Give a vertex the rank equal to the largest number of *further* vertices on a path starting there and strictly increasing in this order. A forward edge strictly decreases rank: prepend its first vertex to a maximizing path from the second. Strict order prevents repetition. The ranks are therefore a proper coloring with values from $0$ to $mp-1$.

Two distinct vertices are adjacent in one of the graphs, so the pair of ranks distinguishes them. Consequently

$$
n\le mp(G)\,mp(\overline G),
$$

which gives the lower bound by AM–GM. This is the two-color product argument; see also [Caro, Yuster and Zarb, *Ramsey numbers for degree monotone paths*](https://arxiv.org/abs/1503.07891v1), §2.

## Construction

A disjoint union of cliques has short paths if all cliques are small. But equal sizes create ties between parts in the complement. We keep the large cliques equal and distinguish them by their numbers of neighbors in a small set of helpers. Pairing cliques makes the effect on the helpers uniform.

Put

$$
m=\lfloor\sqrt n\rfloor,\qquad
a=\left\lfloor\frac{m-1}{2}\right\rfloor,\qquad
t=n-2am.
$$

Here $m\ge12$, $a\ge5$ and $m-2\le 2a\le m-1$. Since $m^2\le n\le m^2+2m$, we have $m\le t\le4m$.

* Take $2a$ **main cliques** of order $m$, paired as $A_i,B_i$ for $1\le i\le a$. There are no edges between main cliques.
* Partition the other $t$ vertices, the **helpers**, into disjoint cliques of distinct sizes, again with no edges between cliques on that side. Take the least $q$ such that $T_q=q(q+1)/2\ge t$. Use sizes $1,\ldots,q$, omitting $T_q-t$ if positive. This works since $T_q-t<q$. The same triangular deletion appears in the two-color construction of Caro–Yuster–Zarb, §2.
* Number the helpers $1,\ldots,t$ in any order. Join every vertex of $A_i$ to the first $i$ helpers and every vertex of $B_i$ to the remaining $t-i$. These are all the cross edges.

There are at most $q$ helper cliques, each of size at most $q$. Minimality gives

$$
q^2<2t+q\le 8m+q.
$$

In particular $q\le m$, since otherwise $q^2\ge12q>8m+q$. Thus $q^2\le 9m$.

## Why both path lengths are small

The degrees in $A_i$ and $B_i$ are $m-1+i$ and $m-1+t-i$, respectively. All $2a$ values are distinct since $2a<t$. Every helper is joined to exactly one entire main clique per pair. Its degree in a helper clique of order $s$ is therefore $am+s-1$. These degrees distinguish the helper cliques and exceed all main degrees since

$$
m-1+t\le 5m-1<am.
$$

It follows that the degree classes in $G$ are precisely the individual cliques of the construction. Complementation replaces each degree $d$ by $n-1-d$, preserving the classes.

* **In $G$**, a degree-monotone path crosses between the two sides at most once, by strict separation of their degree ranges. Within each side it stays in one clique. Hence $mp(G)\le m+q$.
* **In $\overline G$**, a degree class is independent. Consecutive degrees on a path are unequal, so a degree-monotone path is strictly monotone and visits each class at most once. Hence $mp(\overline G)\le 2a+q\le m+q$.

As $m\le\sqrt n$ and $q\le3\sqrt m$, this proves the claimed bounds.

## Consequence for two-color Ramsey numbers

In the notation of [Caro–Yuster–Zarb](https://arxiv.org/abs/1503.07891v1), $M_2(k)$ is the least $N$ such that **for every** $n\ge N$, every two-coloring of the edges of $K_n$ gives a spanning color graph with a degree-monotone path of order at least $k$. The two graphs are complements. Reversing a decreasing path gives an increasing one, and a longer path can be truncated.

For $k\ge64$ we get

$$
\bigl(k-3(\lfloor\sqrt k\rfloor+1)\bigr)^2+1
\le M_2(k)\le (k-1)^2+1.
$$

The upper bound is the known product bound (their Theorem 1.2). For the lower bound let $d=3(\lfloor\sqrt k\rfloor+1)$ and $m=k-d$. We have $m\ge12$ since $8\lfloor\sqrt k\rfloor\le k$. Use the construction at $n=m^2$. Both path orders are at most $m+q$, with $q^2\le 9m\le9k<d^2$, hence both are less than $k$. This one bad order forces $M_2(k)>m^2$ without any heredity assumption.

In particular $M_2(k)=k^2-O(k^{3/2})$. This does **not** decide their Conjecture 5.3, which asks whether the deficit from $(k-1)^2$ tends to infinity.

## Lean verification

[DegreeMonotoneNordhausGaddum.lean](../../lean/Conjectures/DegreeMonotoneNordhausGaddum.lean) defines `DMP`, `mp`, `S` and `M₂`. The main results are `product_bound`, `construction`, `S_lower`, `S_upper`, `sharp_constant` and `ramsey_bounds` in namespace `DegreeMonotoneNordhausGaddum`.
