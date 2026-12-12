# Property O with 52 directed 4-edges on eleven vertices

**Construction.** We prove $f(4)\le 52$, improving the upper bound $60$ but not determining $f(4)$.

**Related result.** A critical $k$-digraph has at least $|V|+k-1$ diedges for every $k\ge3$, so Barbosa’s $|V|+2$ bound is not sharp for any $k\ge4$. [Zixuan He, *A linear excess bound for critical Property O hypergraphs*](https://zenodo.org/records/25125623) (12 December 2026) also proves this exact bound using a FIFO ordering. We include our independent proof and Lean verification below, without claiming priority for the critical bound. The 52-edge construction is separate.

[Barbosa, concluding remarks](https://arxiv.org/abs/2612.16926v1) asks for $f(4)$: the minimum number of ordered quadruples of distinct vertices, on **distinct underlying four-sets**, such that every linear order makes at least one quadruple increasing. [Kronenberg, Kusch, Lamaison, Micek and Tran, Theorem 1.3 and §2.1](https://arxiv.org/abs/1703.09767v4) give $25\le f(4)\le 60$. For the upper bound they use ten quadruples per ordering of three base vertices: one initial edge and three repairs for each of three possible failures. We use nine instead and arrange for two of the nine-edge lists to share a quadruple in each half of the construction.

## A comparison tree

Write $uvwt$ for the ordered quadruple $(u,v,w,t)$. On six distinct vertices define

$$
\begin{aligned}
F(x,y,z;a,b,c)=\{&
axyz,\ xyzb,\ xabz,\\
&xbac,\ xyca,\ cyza,\\
&bxyc,\ bcyz,\ cbaz\}.
\end{aligned}
$$

**Claim.** If $x<y<z$, some member of $F$ is increasing.

If none of the first three works, then $x<a$, $b<z$ and hence $b<a$. Now compare $c$ with $y$.

- If $y<c$, then $c<a$ gives $xyca$. Otherwise $a<c$, and we get $xbac$ if $x<b$, or $bxyc$ if $b<x$.
- If $c<y$, then $b<c$ gives $bcyz$. Otherwise $c<b$, and we get $cyza$ if $z<a$, or $cbaz$ if $a<z$.

## Sharing an edge

For ten distinct vertices take the union

$$
\begin{aligned}
W(x,y,z,a,b,c,d,e,f,g)={}&F(x,y,z;a,b,c)\\
 &{}\cup F(z,x,y;c,d,b)\\
 &{}\cup F(x,z,y;e,f,g).
\end{aligned}
$$

When $x<y$, the three terms handle respectively $y<z$, $z<x$ and $x<z<y$. The substitution in the second term makes its sixth quadruple equal to the first term's seventh: both are $bxyc$.

On vertices $0,\ldots,10$, use

$$
W(0,1,2,3,4,5,6,7,8,9)\ \cup\ W(1,0,3,4,6,7,8,9,10,2).
$$

The first wing covers $0<1$ and the second covers $1<0$, where $<$ denotes the order being tested.

## Support check

Here are the underlying sets, each written in sorted **label** order with $A=10$. The three rows per wing correspond to the three terms of $W$, omitting the shared quadruple from the second. The 52 strings are distinct.

```text
0123 0124 0234 0345 0135 1235 0145 1245 2345
0125 0126 1256 2456 0245 0246 0146 1456
0127 0128 0178 0789 0279 1279 0289 1289 1789

0134 0136 1346 1467 0147 0347 0167 0367 3467
0137 0138 0378 3678 1367 1368 0168 0678
0139 013A 019A 129A 1239 0239 123A 023A 029A
```

The comparison tree proves coverage without a search. As an independent check, run `python3 results/property-o-four-edges/verify.py` from the repository root. It tests all orders by inserting one vertex at a time, pruning as soon as an increasing quadruple is present. It also checks that swapping the first two entries of the edge `3012` destroys coverage without changing any support.

## The excess of a critical digraph

Call a $k$-digraph **critical** if it has Property O but no proper subdigraph has it (removing vertices or diedges is allowed). [Barbosa, structural theorem and concluding remarks](https://arxiv.org/abs/2612.16926v1) proves that a critical $k$-digraph on $n$ vertices with $m$ diedges satisfies $m\ge n+2$ when $k\ge 3$, and asks whether this is sharp beyond $k=3$.

**Theorem.** For every $k\ge3$, a critical $k$-digraph has $m\ge n+k-1$. Thus the answer is no for every $k\ge4$.

*Proof.* Every vertex $x$ starts a diedge (Barbosa's first/last lemma). Indeed, delete $x$ and all incident diedges, take an order avoiding all remaining diedges by criticality, and put $x$ first. Any increasing diedge in the resulting order must use $x$, hence start with it.

Keep one such diedge for each $x$, and write $g(x)$ for its last vertex. Suppose there are at most $b=k-2$ other diedges. We order the vertices so that

1. all these other diedges **end** among the first $b$ positions, and
2. for every $x$, the position of $g(x)$ is at most that of $x$ plus $b$.

Start a queue with the last vertices of the other diedges, one request per diedge in any order. Until every vertex has been output, pop the front request if there is one. If it names a vertex not yet output, output that vertex; if the request was stale or the queue was empty, output any unused vertex. In each case, writing $x$ for the vertex just output, append the request $g(x)$.

The queue always has length at most $b$, since $b\ge1$. Each request is fulfilled by the time it is popped: either it is processed then or the requested vertex has already appeared. If the algorithm ends before a request is popped it has also been fulfilled. So every initial request is fulfilled in the first $b$ steps, and the request appended at step $i$ is fulfilled by step $i+b$. This proves both properties.

But an increasing diedge of length $k$ ends at least $k-1$ positions after it starts. Neither class of diedges can do this, contradicting Property O. $\square$

The proof does not claim that the new structural bound is sharp. It gives a vertex bound for a critical example of given size, not the exact value of $f(4)$.

## Formal verification

In `lean/Conjectures/PropertyOFourEdges.lean`, `PropertyOFourEdges.fifty_two_edges` proves existence, simplicity, size and coverage. `PropertyOFourEdges.Critical.critical_bound` proves the theorem for arbitrary finite vertex and diedge sets, encoding a linear order by distinct natural-number ranks. Such ranks suffice: number the vertices in order to encode any given linear order, and conversely compare any two vertices by their ranks. The ranks outside the vertex set are irrelevant.
