# Daykin's three-wise union conjecture via sum-free sets

**Theorem.** Let $|X|=n\ge 4$. If $\mathcal F\subseteq 2^X$ covers $X$ but no three members (repetitions allowed) cover $X$, some point belongs to at most $2^{n-4}$ members. In case of equality the downward closure of $\mathcal F$ consists of all sets meeting a fixed four-set in at most one point. This last family itself attains equality.

This is the $r=3$ case of [Frankl and Wang, Conjecture 1.4](https://arxiv.org/abs/2612.09658). The proof is computer-assisted, using an exact integer certificate on a **fixed six-dimensional space**, independent of $n$. We first prove a stronger statement needing no order on the Boolean cube.

## The sum-free theorem

Write $G=\mathbb F_2^n$. A set $U\subseteq G$ is sum-free if $x+y=z$ is impossible with $x,y,z\in U$. Put $f=1_U$, $a=\mathbb E f$, and $\lambda_\xi=\mathbb E_x f(x)(-1)^{\xi\cdot x}$. Expectations are uniform, and separately sampled vectors are independent unless specified otherwise.

**Claim.** For every sum-free $U$,

$$
a+\min_\xi\lambda_\xi\le 1/8.
$$

Equality holds precisely for inverse images under surjective linear maps to $\mathbb F_2^4$ of the set

$$
P=\{e_1,e_2,e_3,e_4,e_1+e_2+e_3+e_4\}.
$$

In graph terms, the least signless Laplacian eigenvalue of a triangle-free Boolean Cayley graph is at most one eighth of its order. Indeed, join $x,y$ when $x+y\in U$. Sum-freeness is exactly the triangle-free condition for these loopless graphs, and the eigenvalues of degree matrix plus adjacency matrix are $|G|(a+\lambda_\xi)$. Our use of local test functions is inspired by the general triangle-free graph bound of [Cai, Chen and Zhang](https://arxiv.org/abs/2610.14503). We sample linear configurations, so every test reduces to counting in small sum-free sets rather than general triangle-free graphs.

### Two nonnegative forms

Suppose $a+\min_\xi\lambda_\xi\ge 1/8$. For any real function $g$ on $G$, the two quantities

$$
\begin{aligned}
Q(g)&=\mathbb E_{x,y} f(x+y)g(x)g(y)+(a-1/8)\mathbb E_x g(x)^2,\\
F(g)&=(\mathbb E_x g(x))^2
\end{aligned}
$$

are nonnegative: the characters are an orthonormal eigenbasis of the operator $g\mapsto\mathbb E_y f(x+y)g(y)$ with eigenvalues $\lambda_\xi$.

A test fixes a table $L$ (described below) and chooses one of $Q,F$. Sample $t_1,t_2$ in $G$ and let $T:\mathbb F_2^2\to G$ send the coordinate vectors to them. Write $B_x$ for the four-bit mask of $i\mapsto f(x+Ti)$, with the value at $i$ giving bit $i$. Use binary coordinates throughout, starting at bit zero. For each of the four characters $h$ of $\mathbb F_2^2$, put

$$
g_{T,h}(x)=\mathbb E_z L(B_0,h,B_x,B_z,B_{x+z}).
$$

Sum the chosen form over $h$ and average over $T$. Finally sum over the tests with positive integer weights. Denote the resulting nonnegative quantity by $S$.

**Why six dimensions suffice.** Expand the two table factors using separate auxiliary samples $z,w$. The first term of $Q$ uses the six samples $t_1,t_2,x,z,y,w$. For its second term use the table factors at $(x,z)$ and $(x,w)$ and use $f(y)-1/8$ as multiplier: $y$ is independent of the other five samples. The expansion of $F$ uses $(x,z)$ and $(y,w)$ with multiplier one. Thus $S$ is the expectation of a score on the inverse image of $U$ under a uniform linear map $\mathbb F_2^6\to G$. These maps need not be injective. Precomposition by any invertible linear change of basis preserves the distribution, so we may average the score over **all ordered bases** of $\mathbb F_2^6$. Call this averaged score $s(A)$ on a restriction $A\subseteq\mathbb F_2^6$. Every restriction is sum-free.

More explicitly, on the six-space take $f=1_A$ and let $t_1,t_2,x,z,y,w$ be an ordered basis. With $l(x,z)=L(B_0,h,B_x,B_z,B_{x+z})$, a single test and character contribute the following before weighting, summing and averaging over bases:

$$
\begin{cases}
1_A(x+y)l(x,z)l(y,w)+(1_A(y)-1/8)l(x,z)l(x,w), & Q,\\
l(x,z)l(y,w), & F.
\end{cases}
$$

The individual scores on the six-space need not be nonnegative: it is their expectation under the uniform linear map that equals the nonnegative sum of forms.

### Finite certificate

For the supplied tests, the following are exact finite checks:

1. $s(A)\le 0$ for every sum-free $A\subseteq\mathbb F_2^6$.
2. If $s(A)=0$, then up to linear isomorphism $A$ is the preimage by coordinate projection of one of
   * the empty set;
   * a singleton $\{e_1\}$ in dimension $1,2$ or $3$;
   * $\{e_1,e_2,e_3\}$ in dimension $3$;
   * $P$ in dimension $4$.

We detail the computation below. Consequently $0\le S=\mathbb E_A s(A)\le 0$, and **every** linear map has one of the listed inverse images, since each map has positive probability.

### From the zero scores to the equality example

An odd relation is an odd-length list from $U$ summing to zero. There must be one: otherwise sending every element of $U$ to $1$ defines a consistent linear functional on its span, which extends to $G$ and gives a coefficient $-a$. Take a shortest odd relation. Its length is at least five.

If there were no length-five relation, then for any four elements of $U$, map four basis vectors of the six-space to them and the remaining two to zero. The last case $P$ is impossible: in a surjective pullback of $P$, lifting the first four terms and taking their sum gives a length-five relation, which would map to one in $U$. In each remaining nonempty case at most three projected values are allowed. Two of the four basis vectors therefore have identical projection (after the change of basis), and their sum with any third projects to the value of the third. Hence some three of the four elements have sum in $U$. Applied within the shortest odd relation, replacing those three by their sum gives a shorter odd relation, a contradiction.

So there is a length-five relation. Its elements have no nonempty proper subrelation, since one of that subrelation and its complement would be odd of length one or three. Their span $K$ has dimension four, with those elements identified with $P$. For every subspace $H$ of dimension at most six containing $K$, take a surjection from the six-space to $H$. Its inverse image of $U$ contains a length-five relation (lift the first four terms and take their sum as the fifth). Only the $P$ case is possible: all other listed sets admit a functional constantly one on the set. Thus the inverse image is the pullback of $P$ by a surjection to dimension four. This latter surjection factors through $H$: the kernel of the map to $H$ acts by translations preserving the inverse image, while $P$ has no nonzero translation period since it has odd size. The induced map on $K$ is an isomorphism because the images of the five elements again form a minimal relation. Composing with its inverse, we have a linear projection $H\to K$ fixing $K$ under which $U\cap H$ is the preimage of $P$.

Take a complement $V$ of $K$. For every $v\in V$, the set of $k\in K$ with $v+k\in U$ is a translate $P+b(v)$, by the result for $K+\langle v\rangle$. The translating vector is unique. Applying the same result to $K+\langle v,w\rangle$ shows $b(v+w)=b(v)+b(w)$. Hence $U$ is the preimage of $P$ under $k+v\mapsto k+b(v)$. Conversely $P$ is sum-free, and a character of weight $j$ has sum $4-2j+(-1)^j$ on $P$. The least sum is $-3$. Surjective linear pullback preserves the density $5/16$ and the nonzero Fourier coefficients (characters nontrivial on the kernel give zero). Thus $a+\min\lambda_\xi=2/16$, proving the claim including equality.

## Deduction of Daykin's bound

Pass to the downward closure $\mathcal D$ of $\mathcal F$, preserving non-covering by three and not decreasing any degree. Identify subsets with vectors and put $U=\{X\setminus D:D\in\mathcal D\}$. Three vectors in $U$ summing to zero cannot have a common one, so the corresponding three members of $\mathcal D$ would cover $X$. Hence $U$ is sum-free.

For a point $i$ put $d_i=2^{-n}|\{D\in\mathcal D:i\in D\}|$. Then $\lambda_{\{i\}}=2d_i-a$. For every frequency containing $i$, the absolute coefficient is at most $a-2d_i$: pair each vector of $U$ with bit $i$ zero with the vector having this bit switched on. Upward closure allows all these cancellations. This is the singleton observation of Frankl and Wang in complementary notation. Therefore

$$
2\min_i d_i=a+\min_\xi\lambda_\xi\le 1/8.
$$

If the original minimum degree equals the bound, then $U$ is a pullback as in the claim. Each coordinate on which $U$ depends has strictly negative singleton coefficient by upward closure. Its coordinate functional therefore vanishes on the kernel. The space of such functionals has dimension four, and distinct coordinate functionals are linearly independent, so at most four coordinates are active. At least four are active by the reduced density $5/16$. On these four, the downset contains every singleton by covering and no pair, since a pair and the remaining two singletons would cover the four, and inactive coordinates are free. This proves the asserted equality description. The indicated family plainly covers, no three members cover, and each of the four points has degree $2^{n-4}$. Any other point has degree $5\cdot 2^{n-5}$.

## Reproducing the finite checks

From the repository root run

```sh
python3 results/daykin-three-union/verify.py
```

This uses Python 3.10+ and a C++17 compiler (g++). The verifier includes its counting routine as source, compiled in a temporary directory. No optimizer, random choices or floating-point tests are involved.

### Tests and symmetries

Each of the 43 lines of `data/weights.txt` gives $s,h$, the form ($Q$ or $F$), the positive weight, then pairs `tag:value`. A tag $B+16C+256D$ prescribes $L(s,h,B,C,D)$. Here $s=B_0$, and $h$ is encoded by the mask for the character $\chi_h(i)=(-1)^{h\cdot i}$. For a mask $B$ write $B[g,u]$ for the mask with bit $i$ equal to the old bit $g i+u$. Extend each prescription by the following rule, for $g$ invertible in dimension two and $u,v$ two-vectors:

$$
L(s[g,0],g^\top h,B[g,u],C[g,v],D[g,u+v])
=\chi_h(u)L(s,h,B,C,D).
$$

Also allow swapping the last two masks. These transformations describe changes of basis on the two-space, changes of lifts of $x,z$ by $Tu,Tv$, and replacement of $z$ by $z+x$. They are closed under composition (swapping the last two masks interchanges $v$ and $u+v$). The verifier checks consistency, with all uncovered entries zero. Only $h=0$ occurs for $F$ tests.

### Counting the averaged score

For an ordered basis in dimension six, first fix the plane spanned by $t_1,t_2$. There are $63\cdot62/6=651$ planes. Choose just one basis per plane: changing it merely permutes the four $h$ in the sum. Fix linear representatives of the quotient $J$ of order $16$. Use $B_x$ for the restriction mask on the coset represented by $x\in J$. In the following write

$$
l(x,z)=L(B_0,h,B_x,B_z,B_{x+z}),\qquad
W_h(B)=\sum_{i:B(i)=1}\chi_h(i).
$$

The verifier adds the following expressions per plane and character, with test weights. Their sum is $651\cdot20160\,s(A)$.

* **Two different first arguments.** Take ordered bases $x,y,z,w$ of $J$. There are $15\cdot14\cdot12\cdot8=20160$. With lift offsets $i,j$ at $x,y$, the product $l(x,z)l(y,w)$ acquires the sign $\chi_h(i+j)$, independently of the lifts of $z,w$. For the first term of $Q$ the average multiplier is $\mathbb E_{i,j}\chi_h(i+j) B_{x+y}(i+j)=W_h(B_{x+y})/4$, since $i+j$ is uniform. For $F$ the multiplier is one since $h=0$. Replacing $z$ by $z+x$ or $w$ by $w+y$ does not change the product; neither does swapping the two pairs. Thus take only $x<y$, $z<z+x$, $w<w+y$ in the integer ordering, giving $2520$ terms. For $Q$ add $2W_h(B_{x+y})l(x,z)l(y,w)$ per term, and for $F$ add $8l(x,z)l(y,w)$.
* **Same first argument, $Q$ only.** Take independent $x,z,w$ in $J$, with $z<z+x$ and $w<w+x$. There are $15\cdot7\cdot6=630$ choices. Independence here amounts to choosing distinct nonzero classes of $z,w$ modulo $x$. The lift signs at $x$ cancel. Let $b$ count members of $A$ outside the five-space lying over the span of $x,z,w$. The sixth basis vector is uniform over the $32$ vectors outside that space, so the multiplier averages to $b/32-1/8$. Since $20160/630=32$, add $(b-4)l(x,z)l(x,w)$ per choice.

The C++ routine collects coefficients of products of two table entries, absorbing the lift signs before applying the table values. Each coefficient uses at most $651\cdot4(2520\cdot8+630\cdot28)$ in absolute value, within signed 32-bit range. Products with table values, weights and all final scores use unbounded Python integers.

### Exhaustiveness and certificate discovery

The verifier starts with the empty set and adjoins one nonzero vector at a time outside both the current set and its pair sums. This generates precisely the sum-free extensions. Every nonempty sum-free set arises by such extension after deleting a point. It suffices to extend one representative per linear isomorphism class since linear maps preserve sums and the averaged score. To prune, label each vector by membership and the numbers of ordered representations by two and by three members. A matching multiset of labels is **not** taken as proof of equivalence: the verifier constructs a linear bijection matching the labels by extending bases one vector at a time. This gives 539 restrictions to check. Six have score zero, and each is checked by isomorphism against the displayed list. Finally the verifier corrupts one weight and checks rejection.

For context, the tables were found by treating the two forms as matrices in the table entries and searching for positive semidefinite combinations with nonpositive orbit scores. The extra independent sample in the diagonal term allows a single certificate for all densities. The pullbacks of $P$ predict tight orbits: averaging the matrices over maps to the four-space and restricting to their nullspaces helps find the combination. Rounding directions and solving for positive weights then gives an integer certificate. This search is not used in verification.
