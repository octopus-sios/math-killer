# A 36-point non-planar line-all-even set

Daniel Kalmanovich and Gabriel Nivasch ask in [*Line-all-even sets in all dimensions*, §5, first problem](https://arxiv.org/abs/2612.11566) for the minimum size of a non-planar line-all-even set in three dimensions. Their bounds are 10 and 40. We lower the **upper bound to 36**. We do not prove minimality. The same construction in four dimensions gives **68** instead of the 200 from their general bound.

## Construction

Let $d=3$ or $4$. Orient the edges on the coordinate indices by $1\to2\to3\to1$; if $d=4$, also direct all three edges to vertex 4. Put $K=\{-4,-1,1,2,4\}$ and take

$$
S=\{\pm4e_i:1\le i\le d\}
\ \cup\!
\bigcup_{i\to j}\{k(e_i\pm e_j):k\in K\}.
$$

Thus every pair of indices gives two diagonals, each carrying two opposite pairs and a single extra point. The orientation determines which end receives that point. The coordinate supports show that there are $2d+10\binom d2$ distinct points. The differences $8e_i$ span, so $S$ affinely spans the whole space.

## Direct finite proof

A direction that is not a secant has $|S|$ occupied lines. For the others, take the difference of each pair of distinct points, divide by the gcd of the coordinates, and make the first nonzero coordinate positive. For each distinct resulting vector $u$, let $j$ be the first index with $u_j\ne0$. Count the distinct values of

$$
p\longmapsto u_j p-p_j u,\qquad p\in S.
$$

Two values agree exactly when the difference of the arguments is a real multiple of $u$. This counts whole lines, even in the presence of collinear triples. The full tally is below, with entries written as **occupied lines : number of directions**.

| Dimension | Secant directions | Tally |
| --- | ---: | --- |
| 3 | 157 | 20:6, 22:3, 28:12, 30:4, 32:12, 34:120 |
| 4 | 616 | 42:9, 44:3, 46:1, 48:3, 54:6, 56:2, 60:48, 62:16, 64:24, 66:504 |

Every occupied-line count is even. Run `python3 verify.py` in this directory to reproduce the tally using just integers. It also checks that changing one non-axis point in each configuration creates an odd direction.

The [Lean formalization](../../lean/Conjectures/LineAllEvenNonplanarMin.lean) covers the three-dimensional bound only; 68 is a supplemental result verified by the exact computation and argument here. It uses another count: insert the points in reverse order and record the distinct directions from each new point to earlier ones. In any direction, the number of records plus the final number of occupied lines equals the number of points. The kernel checks that all records pair off by direction.

## Why the orientations work

Here is a second way to see the parity. For a direction $u$ count the **loss** $|S|-n_S(u)$: each occupied line with $m$ points contributes $m-1$. We sort directions by the number of their nonzero coordinates. A secant has at most four.

**One or two coordinates.** In the coordinate plane for $i\to j$, the 14 points have the following losses, in coordinates $(i,j)$. Reflection in the first axis preserves the set. This small table can be obtained by subtracting the number of distinct $bx-ay$ from 14 for $(x,y)$ equal to $(\pm4,0),(0,\pm4),(k,\pm k)$ with $k\in K$.

| Direction $(a,b)$ up to reflection | Loss |
| --- | ---: |
| $(1,0),(1,1)$ | 7 |
| $(0,1)$ | 8 |
| $(3,1),(1,3)$ | 4 |
| $(5,1),(1,5),(2,1),(1,2),(3,5),(5,3)$ | 2 |
| Other | 0 |

For $u=e_i$, the line through the origin contributes 1. Every other contributing line lies in just one coordinate plane through that axis, since its points must have identical coordinates outside $i$ and support of size at most two. After excluding the origin line, the plane for indices $i,j$ contributes an odd loss exactly when $j\to i$. The indegrees are odd, giving even total loss.

For $u$ supported on $i,j$, any contributing line outside their plane must join points on diagonals with supports $\{i,k\},\{j,k\}$ at the same nonzero coordinate $k$. At fixed $k$-coordinate of magnitude 1 or 4, both signs on each of $i,j$ occur, so contributions cancel in pairs. At magnitude 2, the coordinate on the winning index of each edge must be $+2$. If $k$ wins both edges, at $k$-coordinate $+2$ all four pairs occur, and none occur at $-2$. If $k$ loses both, the two levels give identical pairs. If $k$ wins just one, only level $+2$ contributes, once for each diagonal direction. Thus only the two diagonal directions can have an odd outside contribution. Each receives one modulo two for every $k$ beating exactly one of $i,j$. The parity of this number is the sum of their indegrees minus 1 modulo two, hence odd, cancelling the plane contribution.

**Three coordinates.** Group pairs by their linear span through the origin. On a secant line of this direction any two points span the same plane: the line cannot pass through the origin, as each point has support at most two. There are two types.

* An axis and a diagonal on disjoint supports span a plane containing just those two supporting lines. All cross pairs count once. The opposite points on the axis cancel contributions from each opposite pair on the diagonal, leaving precisely the directions with absolute coordinate ratios $2:1:1$, doubled coordinate on the axis, once each.
* Two diagonals sharing one index span a plane containing three supporting lines. Write their generators as $f_1,f_2,f_3$ with $f_1+f_2+f_3=0$, each a signed sum of two unit vectors. Indeed, signs on the first two can cancel the shared coordinate, giving the third by negation. On line $i$ the coefficients are $K$ or $-K$. For any pair of lines, the parity of the number of pairs giving a fixed coefficient ratio is odd only at the ratio of the two unpaired coefficients: in $K/K$ every ratio other than 1 occurs evenly, by direct enumeration.

  We must correct pair counting once per collinear triple. For points $a_i f_i$, collinearity means $\sum_i 1/a_i=0$. Since the absolute reciprocals are $1,1/2,1/4$, the coefficients, up to permutation, are $(t,t,-t/2)$ with $|t|=2$ or $4$. For direction $f_1-f_2$, a triple with $|t|=2$ occurs exactly when the first two unpaired coefficients have the same sign. This cancels precisely the odd pair contribution in that direction. There is always exactly one triple with $|t|=4$, its sign dictated by the third unpaired coefficient. Unequal signs of the first two unpaired coefficients give a pair along $f_3$, outside this case. The same reasoning applies to each pair of generators.

Consequently the three-diagonal planes also give precisely the directions with absolute ratios $2:1:1$, once each: the doubled coordinate is the common index of the first two diagonals, and the signs of the other two coordinates determine those diagonals uniquely. The two plane types cancel.

**Four coordinates.** Only disjoint diagonals contribute. Each such pair lies in a plane with no other supporting line, so the ratio argument leaves just the pairs of unpaired points. For a direction with all absolute coordinates equal, prescribe signs on the four indices. For each of the three perfect matchings, the corresponding pair contributes exactly when the two winning indices have opposite prescribed signs. Modulo two the sum is therefore the sum of outdegrees of the negative indices, since every edge occurs once. The outdegrees are $2,2,2,0$, all even. This completes the parity proof.
