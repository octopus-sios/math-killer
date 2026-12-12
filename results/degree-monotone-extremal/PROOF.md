# Beating the distinct-part bound for degree-monotone paths

There is a graph on **93 vertices with 3,880 edges** in which no degree-monotone path has 13 vertices. The best complete 12-partite graph with distinct part sizes has **3,878 edges**. This disproves the conjecture in [Caro–Lauri–Zarb, *Degree Monotone Paths*, §5, p. 16](https://arxiv.org/pdf/1405.1812v1#page=16) and answers **no** to the all-orders equality in [Caro–Tuza, *The Albertson–Turán problem and degree-monotone paths*, §6, item 1](https://arxiv.org/pdf/2612.16388v1#page=11). In fact there are infinitely many such pairs of parameters.

## Statements and conventions

Write $M(n,r)$ for the maximum number of edges of a simple graph on $n$ vertices with $\operatorname{mp}(G)\le r$. Here $\operatorname{mp}(G)$ is the largest **number of vertices** of a path on which degrees in $G$ are weakly increasing or weakly decreasing. Write

$$
B(n,r)=\max_{a}\sum_{i<j} a_i a_j
=\binom n2-\min_{a}\sum_i\binom{a_i}{2},
$$

where $a$ runs over strictly increasing lists of $r$ positive integers with sum $n$. The two expressions count the same edges of a complete multipartite graph, directly or by subtracting within-part pairs. Vertices of part $i$ have degree $n-a_i$, so a degree-monotone path can visit each part at most once.

* Caro–Lauri–Zarb (CLZ), with $k=r+1$, write $f(n,k)=M(n,r)$ and $g(n,k)=B(n,r)$ (§3, Proposition 3.4). They conjecture equality for $k\ge3$ and $n\ge (k-1)(k+2)/2=r(r+3)/2$. The conjecture cited here is the one in the **2014 preprint**, arXiv:1405.1812v1. The [journal record](https://www.um.edu.mt/library/oar/handle/123456789/112031) is *Bulletin of the ICA* **74** (2015), 84–102; we do not rely on the wording of that version.
* Caro–Tuza (CT), arXiv:2612.16388v1, reverse the letters: $g(n,r+1)=M(n,r)$ and $f(n,r+1)=B(n,r)=\binom n2-Q_r(n)$. They ask whether equality holds for all $r\ge2$ and $n\ge\binom{r+1}2$.

**Theorem.** For every integer $d\ge4$, set

$$
r=3d,\qquad n=\binom{r+1}2+4d-1=\frac{r(r+3)}2+d-1.
$$

Then $M(n,r)\ge B(n,r)+d^2-3d-2>B(n,r)$.

## Giving the repeated parts new degrees

The key is to separate the size of a class from its **deficit**, meaning $n$ minus its common degree. Start with a complete $r$-partite graph with the following parts:

* one ordinary part of each size $3,4,\ldots,3d$;
* two exceptional parts $X,Y$ of sizes $2d$ and $2d+2$.

Split each exceptional part into two equal halves. Delete just the edges from the first half of $X$ to the first half of $Y$ and from the second half of $X$ to the second half of $Y$. Thus the missing cross-edges form two disjoint copies of $K_{d,d+1}$. The vertex count is $\sum_{i=3}^{3d}i+2d+2(d+1)=n$, and the graph is connected: the first two ordinary parts are completely joined and every other vertex is adjacent to both parts.

An ordinary part of size $i$ has deficit $i$. Vertices in $X$ now have deficit $2d+(d+1)=3d+1$ and those in $Y$ have deficit $2d+2+d=3d+2$. Thus the $r$ parts have different deficits even though part sizes repeat. Adjacent vertices have different degrees, so any degree-monotone path is strictly monotone and has at most $r$ vertices. By summing the deficits,

$$
n^2-2e(G)=\sum_{i=3}^{3d} i^2+2d(3d+1)+(2d+2)(3d+2).
$$

## Optimizing the complete competitor

The optimizer is the list $b$ of all integers from $2$ through $3d+2$ except $2d+3$. This is the instance $t=2$, $q=d-1$ of **CT Proposition 4(i)**; the comparison below proves the needed case directly.

Indeed, deleting $2d+3$ from the interval leaves $r$ entries with sum $\sum_{i=2}^{3d+2}i-(2d+3)=n$. Indexing from zero gives $b_i=i+2$ for $i<2d+1$ and $b_i=i+3$ otherwise. To maximize cross-edges one minimizes the sum of squares, since $2\sum_{i<j}a_i a_j=n^2-\sum_i a_i^2$.

For any competitor $a$, the integers $a_i-i$ are nondecreasing. If $a_i\ge b_i$ everywhere we are done. Otherwise take the last $j$ for which $a_j<b_j$ and put $z=b_j$. For $i\le j$ we have

$$
a_i-i\le a_j-j\le 2,
$$

so $a_i\le b_i\le z$. For $i>j$ we have $z\le b_i\le a_i$. Thus $(a_i-z)^2\ge(b_i-z)^2$ for every $i$. Summing cancels the linear terms, proving optimality.

Subtracting the graph's deficit sum from $\sum_i b_i^2$ gives

$$
\begin{aligned}
2(e(G)-B(n,r))
&=4+(d+1)(3d+1)+d(3d+2)-(2d+3)^2\\
&=2d^2-6d-4.
\end{aligned}
$$

The gain is at least two edges for $d\ge4$. At $d=4$ the two thresholds are $90$ and $78$, both below $93$. The graph's deficit sum is $889$ and the optimal sum of squares is $893$, giving the counts above.

This refutes the two **uniform** equalities. It does not determine $M(n,r)$ exactly or classify the exceptional orders for fixed $r$. The examples have growing $r$ and are consistent with CT's equality for sufficiently large $n$ at each fixed $r$ (Theorem 9 and Corollary 10).

## Formal verification

[Lean 4 proof](../../lean/Conjectures/DegreeMonotoneExtremal.lean) · [Source excerpts](SOURCE.tex)

In the namespace `DegreeMonotoneExtremal`, `pathMax` is $M$, `partMax` is $B$ and `Q` uses the CT minimum. `family` proves the construction and comparison for all $d\ge4$. `witness93` gives the numerical example, and `not_caro_lauri_zarb` and `not_caro_tuza` state the negations with the respective thresholds.
