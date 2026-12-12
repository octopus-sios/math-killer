# Blocks of Wiener minima at diameter three

For a degree $r$, let $S_r$ consist of the orders of finite simple connected $r$-regular graphs of girth at least five and diameter three. This is the $D=3$ spectrum in [M. V. Prizmic, *A cubic counterexample to the minimum-diameter conjecture for the Wiener index of regular graphs*, §7, Question 7.3](https://arxiv.org/abs/2612.04745v1). We give blocks of consecutive orders in this spectrum and thereby answer Question 7.1 affirmatively for infinite families. In fact **every** Wiener minimizer there has minimum possible diameter.

## Results

Let $q$ be a power of two. Intervals below are inclusive; only in part 3 do we take steps of two.

1. For $r=q/2$ and $q\ge128$,
   $[rq,rq+q/2]\subseteq S_r$.
   If also $q=2^m$ with $m\ge14$ and $s=2^{\lfloor m/2\rfloor}$, we have the longer block
   $[rq,rq+(s-1)(q/2-1)]\subseteq S_r$.
2. More generally, suppose $q\ge256$, $3\le r\le q/2$, and
   $r^2\ge 4096 q\log q$ (natural logarithm).
   For even $r$ we have $[rq,rq+q/2]\subseteq S_r$; for odd $r$ we have $rq\in S_r$.
3. For $q\ge2048$, **odd** $9\le r\le q/8$ and $r^2\ge65536 q\log q$, every **even** order in $[rq,rq+q/2]$ belongs to $S_r$.

In particular, for **every sufficiently large degree** we obtain blocks of all parity-allowed orders, of length of order $r^2/\log r$, around $n=\Theta(r^3/\log r)$. Indeed take the largest power of two at most $r^2/(131072\log r)$, which eventually exceeds $8r$ and satisfies $\log q\le 2\log r$.

At every stated order $n$, the exact minimum Wiener index among connected $r$-regular graphs is

$$
\frac n2\left(3(n-1)-r-r^2\right).
$$

Indeed $n>r^2+1$, so no such graph can have diameter two. From each vertex at most $r(r-1)$ others are at distance two. Summing distances using $1,2$ and a floor of $3$ on remaining positive distances gives the bound, with equality precisely for diameter three and girth at least five: the non-returning two-step walks from every vertex must have distinct endpoints outside its neighborhood. This is also the $D=3$ case of Prizmic's Lemma 2.2. It remains to construct the graphs.

These are inclusions, **not** a classification of when $S_r$ itself is an interval. They do not give new failures of the original minimum-diameter conjecture (Question 7.2).

**Background.** The conic independent sets used for the longer interval are known. See [Mattheus, Pavese and Storme, §2.2](https://arxiv.org/pdf/1704.00487), especially their discussion of Mubayi and Williford for even exponents and Theorem 2.14 for odd exponents. Their Corollary 3.4 also gives a $q/2$-regular graph of girth at least five at the single order $q(q+1)/2$. Here we need consecutive orders **and** diameter three. We insert vertices one by one and show that enough short routes survive the accompanying edge deletions.

**Formal scope.** [WienerDiameterGap.interval](../../lean/Conjectures/WienerDiameterGap.lean) proves the first block $[rq,rq+r]$ for $r=q/2$, $q\ge128$, including attainment and the characterization of equality among all connected regular graphs of those parameters. It uses twice the Wiener index (the sum of ordered distances), and expresses girth at least five as exclusion of triangles and uniqueness of a common neighbor when one exists for two distinct vertices. The longer block and the varying-degree results are proved below on paper only.

## A regularity-preserving insertion

Work in $F=\mathbb F_q$. Use the determinant graph on nonzero vectors in $F^2$:

$$
[P,Q]=i b+j a=1,\qquad P=(i,a),\quad Q=(j,b).
$$

This is an affine part of a polarity graph: homogenize the adjacency condition to $i b+j a+z z'=0$ and take $z=z'=1$. There is no square: distinct vectors have at most one common neighbor, by solving the two linear equations, which are inconsistent for distinct proportional vectors. When adjacent, their unique common neighbor is their sum.

Fix a nonzero additive map $L:F\to\mathbb F_2$. Choose $A$ of size $r$ inside $B=\{x:L(x)=1\}$. Take as core all vectors with first coordinate in $A$. Each core vertex has one core neighbor per label in $A$ (solve for the second coordinate), and a triangle is impossible because its labels would sum to zero.

Take also any set $E$ of extra vectors such that:

- every first coordinate $h$ in $E$ is nonzero with $L(h)=0$ and $A+h=A$;
- no two members of $E$ have determinant one.

Use all determinant edges on the chosen vertices, **except** that a core edge $RS$ is deleted if $R+S\in E$. In any potential triangle there are two core vertices and one extra vertex, which is the sum of those two. Hence the deletion destroys every triangle. Each extra vector $Z$ has $r$ core neighbors. At a core vertex $R$, each new neighbor $Z$ costs exactly the old edge to $R+Z$, a core vertex by translation invariance. Different $Z$ cost different edges and these are all losses. Hence the graph is still $r$-regular and has girth at least five. A deleted edge has a two-step replacement.

## Many routes through the core

Take distinct selected vertices $P=(i,a), Q=(j,b)$, and put $d=[P,Q]$. We need only consider $d\ne 1$, since an edge with $d=1$ either survives or has a two-step replacement. For a route $P,R,S,Q$ with intermediate labels $x,y$ and three determinant edges, we need

$$
R=(x,(1+a x)/i),\qquad S=(y,(1+b y)/j),\qquad
i x+j y+d xy=ij.
$$

Indeed the first two formulas give the outer edges, and multiplying $[R,S]=1$ by $ij$ gives the last relation. Before restricting labels, this relation is a partial bijection between $x$ and $y$, as seen in the two cases below. We claim **at least $q/16-1$ pairs** have both labels in $B$.

If $d=0$, then $i\ne j$ since otherwise the vertices coincide, and $y=i+(i/j)x$. The two nonzero linear forms $L(x), L((i/j)x)$ are distinct since multiplication by $1+i/j$ is bijective. They are therefore independent over $\mathbb F_2$, and $q/4$ pairs work.

Otherwise,

$$
(x+j/d)(y+i/d)=c,\qquad c=ij(1+d)/d^2\ne0.
$$

It suffices to find at least $q/16-1$ elements $t\ne0$ with any prescribed two bits $L(t),L(c/t)$. Here is an elementary count. For each bit $e$, let $M_e$ count $t\ne0$ with $L(t)+L(c/t)=e$. Choose $u,v$ so that $u,u+1,v,v+1$ are distinct nonzero elements, forming a set $U$. Its elements sum to zero, whereas

$$
C=\sum_{w\in U}1/w=\frac1{u(u+1)}+\frac1{v(v+1)}\ne0
$$

since in characteristic two equality of the denominators forces $u+v=0$ or $1$. For each of the $q/2$ nonzero $t$ with $L(c C/t)=1$, summing the four bit sums at $wt$ gives $1$. Both bit sums must therefore occur. For each fixed $w$, multiplication by $w$ is injective, so $4M_e\ge q/2$ for each $e$. The two ordered bit patterns contributing to $M_1$ occur equally often by $t\mapsto c/t$; those contributing to $M_0$ differ in count by one, since the first bit takes the value one exactly $q/2$ times. Thus even the smaller count for $M_0$ is at least $(q/8-1)/2$. Translating back by $x=t+j/d$, $y=c/t+i/d$ proves the claim.

## One extra label and varying degrees

Fix $0\ne h\in\ker L$. In the fibre with first coordinate $h$, determinant adjacency pairs the second coordinates $z$ and $z+1/h$. We can therefore choose any number up to $q/2$ of independent extras there.

Discard routes for which

$$
i+x=h,\qquad y+j=h,\qquad\text{or}\qquad x+y=h.
$$

This guarantees that none of the three edges is deleted. The first two tests cost at most one pair each. The last costs at most two: substitution gives a quadratic with leading coefficient $d$, linear with nonzero slope $i+j$ if $d=0$. Thus at least $q/16-5$ pairs remain, a positive number for $q\ge128$. Taking $A=B$ proves the first block since $B+h=B$.

For the variable-degree result, partition $B$ into pairs under addition by $h$ for even $r$, and into singletons for odd $r$ (when no extras will be used). Write $b_0$ for the part size. We seek $r/b_0$ parts whose union $A$ retains a route for every pair of distinct nonzero-first-coordinate vectors with $d\ne1$, even before knowing which endpoints we select.

For any fixed endpoints there are at least $q/32$ surviving label pairs when $q\ge256$. Greedily choose at least $q/256$ of them with disjoint sets of parts: each part appears in at most four pairs by the partial bijection, so a choice eliminates at most eight including itself. Select each part independently with probability $r/q$. For each of the greedily chosen routes the probability of retaining both labels is at least $(r/q)^2$, independently across these disjoint choices. Thus the probability that any endpoints fail is at most

$$
q^4\exp(-r^2/(256q))\le q^{-12}.
$$

The expected number of selected labels is $r/2$, so the probability of exceeding $r$ is at most $1/2$. Consequently some selection works and can be enlarged to exactly $r$ labels by adding parts. This proves the second result.

## A longer block from norm conics

Let $A=B$, $q=2^m$ with $m\ge14$, and $s=2^{\lfloor m/2\rfloor}$. We give the details of the independent set so we can also control the number of lost routes. Use the absolute trace $T:F\to\mathbb F_2$, a nonzero linear map (its polynomial has degree $q/2$). Take a subspace $K$ of size $s$ with $T(uv)=0$ for all $u,v\in K$. For even $m$ one can take the subfield of size $s$: the two halves of the absolute trace sum coincide there and hence cancel. In general, $T(u^2)=T(u)$, so the bilinear pairing is alternating on the trace-zero hyperplane. If $m$ is odd, start with the zero space; after choosing $j<(m-1)/2$ mutually orthogonal independent vectors there, the perpendicular space within the hyperplane has dimension at least $m-1-j>j$, so we can choose another.

Take an anisotropic form

$$
N(x,y)=x^2+xy+\delta y^2
$$

over $F$, choosing $\delta$ outside the image of $t\mapsto t^2+t$ (a two-to-one map onto the trace-zero hyperplane, by additivity, kernel size two and trace invariance under squaring). The union $I$ of the conics $N(Z)=k$ for $k\in K\setminus\{0\}$ is independent: if $[Z,W]=1$ for two such vectors then

$$
N(tZ+W)=N(Z)t^2+t+N(W)
$$

has a root in $F$: multiply by $N(Z)$ and substitute $u=N(Z)t$, obtaining $u^2+u=N(Z)N(W)$ with right side of trace zero. This contradicts anisotropy since the two vectors are linearly independent over $F$.

Each conic contains one point on each of the $q+1$ vector directions: for a direction vector $Z$, the equation $t^2N(Z)=k$ has a unique solution since $N(Z)\ne0$ and squaring is bijective. Discarding the vertical direction leaves $q(s-1)$ candidates. Averaging over nonzero linear forms $L$, each nonzero first coordinate lies in the kernel for a fraction $(q/2-1)/(q-1)$ of the forms. Hence one form permits at least $(s-1)(q/2-1)$ extras; take an arbitrary subset of any requested size.

We bound the routes lost from the two outer edges by $4(s-1)$: the potential sums $P+R$ and $S+Q$ each vary injectively on an affine line (with first coordinate $i+x$ or $y+j$), and on any such line $N$ has degree two with nonzero leading coefficient by anisotropy. Each of the $s-1$ levels thus eliminates at most two per line.

For the middle edge, if $d=0$, then $R+S$ also varies on an affine line with nonzero direction (its first coordinate has slope $1+i/j$). If $d\ne0$, writing $t=x+j/d$ as above gives

$$
R+S=V+t(1,a/i)+(c/t)(1,b/j)
$$

for a constant vector $V$. For each level $k$ the equation $N(R+S)=k$ after multiplication by $t^2$ has degree four with leading coefficient $N(1,a/i)\ne0$. So we lose at most another $4(s-1)$ routes. Since $q/16-1\ge s^2/16-1>8(s-1)$ for $s\ge128$, a route always survives. This proves the longer block.

## Even steps for odd degrees

Here is a variant of the insertion that gives a whole block of parity-allowed orders even for odd degrees. Keep the notation of the varying-degree argument, but assume $q\ge2048$, $r$ odd, $9\le r\le q/8$ and $r^2\ge65536 q\log q$. Choose $L$ nonzero with $L(1)=0$ (the dimension over $\mathbb F_2$ is at least two), and put $h=1$. The parts of $B$ are now $\{x,x+1\}$. We will use one singleton label $u$ and a union $D$ of parts, with $A=\{u\}\cup D$ of size $r$ and the part of $u$ disjoint from $D$.

**A matching and its forbidden routes.** Choose $v,u\in B$ in distinct parts. In this section $a$ denotes the difference between second coordinates of a matched pair. Set

$$
a=\frac{1+u+v}{uv},\qquad f(x)=\frac{1+x}{1+a x}.
$$

Then $a\notin\{0,1\}$ (the labels are not in the same part and neither is $1$), and $f$ is a fractional linear involution interchanging $u,v$: indeed $1+au=(1+u)/v$. Arrange also that $f(v+1)\ne v+1$, interpreting a pole as infinity. This is possible: with $v$ fixed, $a$ depends injectively on $u$, and a fixed point at $v+1$ requires $a(v+1)^2=1$.

We will ensure that $v\in D$ and no $x,y\in D$ satisfy $y=f(x)$. In the fibre of first coordinate $1$, take extras in pairs
$Z=(1,z), Z'=(1,z+a)$, and join each pair by an edge, not a determinant edge. Forbid differences $1$ and $a'=a/(1+a)$ between any two selected second coordinates. We can do this for any even number of extras up to $q/2$: modulo $\{0,a\}$ both forbidden differences are nonzero. An $\mathbb F_2$-linear functional on this quotient taking value one on both exists (they are equal or independent). The preimage of its kernel provides $q/2$ coordinates in pairs, from which we can take any subcollection of pairs.

Use all core determinant edges except those whose sum is a selected extra. Join each extra by determinant edges to the core **only at labels in $D$**. With the new matching this gives degree $r$ at every extra. The same replacement argument as before applies at core vertices with labels in $D$; those with label $u$ neither gain nor lose edges since $u+1\notin A$. Without matching edges there are no triangles or squares by the previous determinant argument. A triangle or square using the matching must consist of one matching edge and a path with internal vertices in the core (the only edges between extras form a matching). Its endpoints $Z,Z'$ have no common core neighbor: subtract the two determinant equations to obtain $a x=0$ for the neighbor label $x$. A three-edge path would require intermediate labels $x,y\in D$ satisfying $x+y+a xy=1$, that is, $y=f(x)$, also impossible.

**Short paths.** Deleted core edges still have two-step replacements. For a missing determinant edge between an extra $Z$ and a core vertex $P$ of label $u$, use the matching edge to $Z'$. Indeed $[P,Z']=1+ua\ne0$, and the vector

$$
Y=(P+Z')/(1+ua)
$$

has label $f(u)=v$ and determinant one with both $P$ and $Z'$. The edge $PY$ survives since $u+v\ne1$, and $Z'Y$ is present since $v\in D$.

For all remaining distinct endpoints it suffices to find a surviving route with both labels in $D$. As before, consider all nonzero-first-coordinate vectors with $d\ne1$, now excluding $i=j=1$ with $d\in\{a,a'\}$ (matched pairs or impossible pairs). The route relation gives

$$
y=g(x)=\frac{i(j+x)}{j+d x}.
$$

It is a nonsingular fractional linear map. None of the four maps $x\mapsto f(x+b)+c$, $b,c\in\{0,1\}$, equals $g$. Indeed $f$ interchanges $0,1$, and $g(0)=i\ne0$ with $g^{-1}(0)=j\ne0$, forcing $i=j=1$ and $b=c$ if equality held. But $f(x+1)+1=(1+x)/(1+a'x)$, so equality would give one of the excluded cases.

**Choosing the parts.** Declare two distinct parts in conflict if some element of one is sent to the other by $f$. This conflict graph has maximum degree two since $f$ is an involution. Discard any part with an internal conflict, including a fixed point. There is at most one such part: $f(x)=x$ requires $a x^2=1$, and $f(x)=x+1$ requires $x=0$ or $1$. The part of $v$ has no internal conflict by construction. Reserve it for inclusion, and remove it, its neighbors and the part of $u$ from the random choices. In total at most five parts are unavailable for random selection.

For each pair of endpoints under consideration, start with the $q/16-5$ lower bound on routes surviving the three deletion tests at $h=1$. Discard routes using any unavailable part, losing at most twenty since a part appears in at most four routes. Also discard routes using conflicting parts. These require $g(x)=f(x+b)+c$ for one of the four choices above. Each equality costs at most two solutions by cross multiplication and nonidentity. This leaves at least $q/16-5-20-8\ge q/32$ routes.

Mark each available part independently with probability $p=r/q$ and keep exactly the isolated marked parts. A remaining route is retained with probability at least $p^2(1-p)^4\ge p^2/2$: mark its one or two required parts and leave all their neighbors unmarked. This event depends on at most six marking decisions. Each decision occurs in the tests of at most twelve routes, since its closed neighborhood has at most three parts. Thus each choice excludes at most $6\cdot12=72$ routes including itself. A greedy choice gives at least $q/(32\cdot72)$ routes with mutually disjoint tests, and the probability that any endpoints fail is at most

$$
q^4\exp(-r^2/(4608q))\le q^{-10}.
$$

The expected number of randomly retained labels is at most $r/2$, so the probability of exceeding $r-3$ is at most $r/(2(r-3))\le3/4$. We can therefore retain routes for all endpoints with at most $(r-3)/2$ random parts. Enlarge this independent set to exactly $(r-3)/2$ parts: each chosen part excludes at most three including itself, and $q/4-5>3(r-3)/2$. Adding the reserved part gives $D$ as required. This proves the claimed even-step block.
