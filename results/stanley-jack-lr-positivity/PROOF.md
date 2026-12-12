# Jack positivity for near-Pieri hooks and Mickler's three-box window rule

Write $g^\lambda_{\mu\nu}=\langle J_\mu J_\nu,J_\lambda\rangle_a$, where $\langle\cdot,\cdot\rangle_a$ is Stanley's $a$-scalar product $\langle p_\rho,p_\sigma\rangle_a=\delta_{\rho\sigma}z_\rho a^{\ell(\rho)}$ and $J_\lambda$ is the integral form normalized by $[m_{1^n}]J_\lambda=n!$ (see `SOURCE.tex`). Equivalently $g^\lambda_{\mu\nu}=j_\lambda\,[J_\lambda](J_\mu J_\nu)$ with $j_\lambda=\langle J_\lambda,J_\lambda\rangle_a$. Write $c^\lambda_{\mu\nu}$ for the ordinary Schur Littlewood–Richardson multiplicity.

**Theorem.** If $\nu=(2,1^{m-2})$ or $\nu=(m-1,1)$, $m\ge2$, and $c^\lambda_{\mu\nu}\le3$, then $g^\lambda_{\mu\nu}\in\mathbb Z_{\ge0}[a]$. There is no bound on the sizes of $\mu,\lambda$ or on $m$. In particular the coefficientwise positivity conjecture holds without any restriction on the output for multiplication by $J_{21},J_{31}$ or $J_{211}$. Indeed, for $\nu=(2,1^{m-2})$ the multiplicity is $c^\lambda_{\mu\nu}=t-1\le m-1$ when $\lambda/\mu$ is a vertical strip with $t\le m$ column groups (§2), and $c^\lambda_{\mu\nu}\le1$ otherwise (§1); so $c\le3$ holds automatically when $m\le4$, covering $J_{21}$ and $J_{211}$, and $J_{31}$ follows by duality. For $J_{2111}$ and larger near-Pieri shapes the result covers only outputs with $c\le3$. This is a statement about the polynomials $g^\lambda_{\mu\nu}$, not the strong single-diagram form of the conjecture.

**Window rule.** [Mickler, Conjecture 3.3](https://arxiv.org/html/2401.01582v3#S3.Thmtheorem3) holds: his specified 26-term sum evaluates to the windowed coefficient for **all** four nonnegative spacing parameters and has weight zero. We prove equality of rational functions, not just agreement of residues at a list of poles. We do not assert the later seven-parameter extension.

The finite calculation below is on **indeterminate column heights and gaps**, not a table of Jack coefficients. For example, the theorem includes $\mu=(3^h,2^h,1^h)$, $\lambda=(4^h,3^h,2^h,1^h)$ and $\nu=(2,1^{4h-2})$ for every $h\ge1$; these all have multiplicity three. [Stanley, §8, especially pp. 112–114](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=37) treated maximal fillings, and discussed $(2,1)$ at multiplicity **one**. The product rules of [Naqvi](https://arxiv.org/abs/1406.3391), [Matveev–Wei](https://arxiv.org/abs/2301.06500) and [Alexandersson–Mickler](https://arxiv.org/abs/2309.13870) likewise do not give the multiplicity-two and -three assertion here. The general positivity conjecture is not settled by this result.

## 1. Two Pieri steps

Use English row indices increasing downwards. For a cell of arm $A$ and leg $l$ write $L=aA+l+1$, $U=a(A+1)+l$, $b=L/U$. Let $H_\rho$ be the product of the lower hooks and denote the product of the upper hooks by the same letter with a prime. The monic Jack basis is $P_\rho=J_\rho/H_\rho$, and the squared norm of $J_\rho$ is $H_\rho H^{\prime}_\rho$. Thus

$$
g^\lambda_{\mu\nu}=H_\mu H^{\prime}_\lambda [P_\lambda](P_\mu J_\nu).
$$

The [vertical Pieri formula](https://arxiv.org/abs/2301.06500) (Macdonald, VI (6.24), specialized at $q=t^a$, $t\to1$) gives $[P_\beta](P_\gamma e_r)=\psi_{\beta/\gamma}$ for a vertical $r$-strip, zero otherwise. Here

$$
\psi_{\beta/\gamma}=\prod_{s\in C\setminus R}\frac{b_\beta(s)}{b_\gamma(s)},
$$

where the product uses old cells in a column but not a row of the added strip. Set $\theta=a-1$ and $\nu=(2,1^{m-2})$. Adding a box to $P_{1^{m-1}}=e_{m-1}$ gives $P_\nu$ with coefficient one, and $e_m$ with coefficient $ma/(a+m-1)$ (telescope the hooks in the column). Since $H_\nu=(m-2)!(a+m-1)$,

$$
J_\nu=(m-2)!\big((\theta+m)e_{m-1}e_1-ma e_m\big). \tag{1}
$$

If $\mu\not\subseteq\lambda$ or the sizes mismatch, Pieri gives zero. If $\lambda/\mu$ is not vertical, the only possible two-step path has one row of size two and $m-2$ singleton rows; all other row-size patterns give zero. In this possible case the **transpose** skew diagram has column lengths $2,1,\ldots,1$. Filling each column by $1,2,\ldots$ from the top gives the unique tableau of maximal weight $\nu'=(m-1,1)$ (the single $2$ must be in the double column). It is semistandard and its reading word is lattice. Stanley's Proposition 8.6 gives the positive hook product for the transpose. Jack duality gives

$$
g^{\lambda'}_{\mu'\nu'}(a)=a^{2|\lambda|}g^\lambda_{\mu\nu}(1/a)
$$

([Bravi–Gandini, Proposition 24](https://arxiv.org/abs/2107.00453)). Thus it suffices to handle vertical strips. The same duality and invariance of Schur multiplicities give the near-row theorem at the end: reversing coefficients preserves nonnegativity (polynomiality of the reversed coefficient is elementary here, since the degree of $g^\lambda_{\mu\nu}$ is at most $2|\lambda|$; it also follows from the [Knop–Sahi integrality theorem](https://arxiv.org/abs/q-alg/9610016)).

There is also a direct cancellation in the nonvertical case which avoids the maximal-filling theorem. Suppose the double row $r$ adds columns $c,c+1$ and let $\kappa$ omit $(r,c+1)$. In $H_\mu H_\lambda^{\prime}\psi_{\kappa/\mu}\psi_{\lambda/\kappa}$ the first Pieri step already gives paired hooks as in §2, except that upper hooks use $\lambda$ rather than $\kappa$. Off column $c+1$ this makes no difference to cancellation: the only arm change in the second step is in row $r$, excluded from the first Pieri product. In column $c+1$ untouched rows telescope. For a row $i<r$ touched in the first step, the second ratio at $(i,c+1)$ converts $U_\lambda$ to $L_\lambda U_\kappa/L_\kappa$, even if the cell was new in $\kappa$. But

$$
L_\kappa(i,c+1)=L_\mu(i,c).
$$

Indeed $\kappa_i=\mu_i+1$ and both relevant column heights equal $r-1$: each row above $r$ reaches $c+1$ in $\kappa$, hence at least $c$ in $\mu$. The matching lower hook of $\mu$ is unused because row $i$ was changed in the first step. These matches are distinct, leaving only positive hook factors.

## 2. Strip coordinates and the bulk hooks

Group the new cells of a vertical strip by column, from right to left. Group $i$ has column $c_i$, height $h_i\ge1$, top row $r_i$ and bottom row $b_i=r_i+h_i-1$. In that column $\mu$ has height $r_i-1$ and $\lambda$ has height $b_i$. The row intervals are disjoint and ordered, so $r_{i+1}>b_i$. Put

$$
p_i=ac_i-b_i,\qquad v_i=\theta+h_i,\qquad x_{ij}=p_i-p_j\quad(i<j).
$$

An admissible last box for $e_{m-1}e_1$ is exactly the bottom box of any one group: it is removable in $\lambda$ and the remaining difference is vertical. Thus there are $t$ paths if there are $t$ groups. At $a=1$, (1) in monic form is $s_\nu=e_{m-1}e_1-e_m$ and all Pieri weights are one. Hence $c^\lambda_{\mu\nu}=t-1$.

The normalization of the one-step Pieri coefficient is

$$
B=H_\mu H^{\prime}_\lambda\psi_{\lambda/\mu}.
$$

This is already a product of positive hooks. For each old cell it takes $L_\mu U_\lambda$ except in $C\setminus R$, where it takes $U_\mu L_\lambda$; for each new cell it takes $U_\lambda$. We will remove the following subproduct:

$$
D=\prod_i v_i\prod_{i<j}(x_{ij}-v_j)(x_{ij}+v_i). \tag{2}
$$

In fact $v_i=U_\lambda(r_i,c_i)$. For $i<j$, $x_{ij}-v_j=L_\mu(b_i,c_j)$ and $x_{ij}+v_i=U_\lambda(r_i,c_j)$. Both old cells lie in a changed row, so these hooks really occur in $B$. For $h_i=1$ they use the same location but different shapes; no hook occurrence is used twice. Consequently $B/D\in\mathbb Z_{\ge0}[a]$, **without** a sign inference from polynomial division.

## 3. The only ratios that do not telescope

Let $\kappa$ omit the bottom new box of group $k$ from $\lambda$. Divide $\psi_{\kappa/\mu}\psi_{\lambda/\kappa}$ by $\psi_{\lambda/\mu}$. Outside the changed rows, all changes telescope. Inside them a factor survives only when a column is changed in a different step from the row:

* In group $k$ itself, the $h_k-1$ earlier new cells have arm zero. Increasing their legs by one gives the telescoping factor $ah_k/v_k$ (also one when $h_k=1$).
* For a group $j<k$, the cells of its rows in column $c_k$ change arm first and finish their leg change at the last step. Write $x=p_j-p_k$. For row $b_j-u$, the ratio from the last step is $(x+u+1)(x+u+\theta)/((x+u)(x+u+a))$. Multiplying for $0\le u<h_j$ gives $(x+h_j)(x+\theta)/(x(x+v_j))$.
* For $j>k$ only the old cell $(b_k,c_j)$ contributes. Its leg increases by $h_j$ before its row changes. With $x=p_k-p_j$, its old lower and upper hooks are $x-v_j,x-h_j$; after the leg change they are $x-\theta,x$. Its factor is $(x-h_j)(x-\theta)/(x(x-v_j))$.

All other changed row/column intersections are simultaneous and excluded from both Pieri products. In the field of rational functions, define

$$
T_k=\frac{h_k}{v_k}\prod_{j\ne k}
\frac{(p_j-p_k+h_j)(p_j-p_k+\theta)}
     {(p_j-p_k)(p_j-p_k+v_j)} .
$$

The path ratio is $aT_k$. Substitution in (1) proves the reduction, for **every** $t$:

$$
g^\lambda_{\mu\nu}=a(m-2)!\,(B/D)\,K_t,\qquad
K_t=D\left((\theta+m)\sum_k T_k-m\right). \tag{3}
$$

The reduction even gives integrality of the **kernel** for arbitrary $t$. Treat the positions, heights and $\theta$ as independent. After multiplication by $D$, the only possible poles in (3) are simple differences of positions. At a collision of positions $i,j$, only $T_i,T_j$ can have a pole. Measured in $p_j-p_i$, the first has residue $\theta h_i h_j/(v_i v_j)$ times the product over the other indices; the second has the opposite residue and the same other factors. All poles thus cancel. Algebraically, multiplying by the Vandermonde gives an integer polynomial divisible by each of its distinct monic linear factors, hence by their product. This establishes polynomiality of the reduced expression, but does not establish the signs of its coefficients.

## 4. Exact sign certificate

Put $z_i=h_i-1$ and $w_i=a(c_i-c_{i+1}-1)+(r_{i+1}-b_i-1)$. These are respectively nonnegative integers and polynomials in $a$ with nonnegative integer coefficients. Successive differences satisfy

$$
p_i-p_{i+1}=1+v_{i+1}+w_i .
$$

First treat $a,z_1,\ldots,z_t,w_1,\ldots,w_{t-1}$ as **independent** variables, building all differences by adding these successive gaps. We give the recurrence used by [the verifier](verify.py) so the sign test can be reproduced without a symmetric-functions library. For each $k$ let

$$
\begin{aligned}
d_k &=v_k\prod_{j<k}(x_{jk}+v_j)\prod_{j>k}(x_{kj}-v_j),\\
n_k &=h_k\prod_{j<k}(x_{jk}+h_j)(x_{jk}+\theta)
             \prod_{j>k}(x_{kj}-h_j)(x_{kj}-\theta).
\end{aligned}
$$

Then $D=\prod d_k$ and $T_k=n_k/(d_k\prod_{j\ne k}|p_j-p_k|)$, where each absolute difference denotes $x_{\min(j,k),\max(j,k)}$. Set $E_{ii}=n_i$ and compute

$$
E_{ij}=\frac{d_jE_{i,j-1}+d_iE_{i+1,j}}{x_{ij}},\qquad
K_t=(\theta+m)E_{1t}-mD. \tag{4}
$$

Indeed $E_{ij}$ is the sum over $i\le k\le j$ of $n_k/d_k$ times $\prod_{l=i}^j d_l$, divided termwise by the product of the absolute differences from $p_k$ to the other points of the interval. In the recurrence each interior term recovers its denominator because $x_{ik}+x_{kj}=x_{ij}$; the endpoint terms are immediate.

Exact expansion gives:

| $t$ | nonzero monomials of $K_t$ | sum of coefficients | least nonzero coefficient |
|---:|---:|---:|---:|
| 1 | 0 | 0 | — |
| 2 | 59 | 192 | 1 |
| 3 | 4,006 | 829,440 | 1 |
| 4 | 524,730 | 334,430,208,000 | 1 |

The verifier multiplies sparse integer polynomials by the displayed linear factors, divides by a monic linear form in a gap variable with **zero remainder checked**, and tests the sign of every surviving coefficient. Its five-bit exponent slots are disjoint: $n_i$ has degree at most $2t-1$, and each interval extension adds at most $t-1$ after division, so the largest undivided degree is at most $t^2+1\le17$. For instance, $K_2=h_1h_2(x_{12}+h_1)(x_{12}-h_2)(v_1+v_2)$. Substituting the actual excess heights and gaps in the table and multiplying the hooks in (3) proves the theorem. The calculation makes no sign claim for $t\ge5$.

## 5. Identification of the three-box window

Take $t=3$, $h_1=h_2=h_3=1$. Write $x=p_1-p_2$, $y=p_2-p_3$, $z=x+y$. The six cells of the window in $\lambda$ are the three new corners and the three pair intersections. Outside them the hooks of $B/D$, after division by the outside part of $j_\lambda=H_\lambda H^{\prime}_\lambda$, give precisely Mickler's window factor $F_R$: the lower-hook ratio along a touched row, the upper-hook ratio along a touched column, and one elsewhere. In this singleton case **all** inside hooks from $B$ are in $D$, so (3) gives

$$
\frac{g^\lambda_{\mu,21}}{j_{\lambda,\mathrm{out}} F_R}
    = a K_3\big|_{h_1=h_2=h_3=1}. \tag{5}
$$

Mickler uses the coefficient of $J_\lambda$ in the product, which is $g^\lambda_{\mu,21}/j_\lambda$. Therefore the left side of (5) is exactly the windowed coefficient in his convention after clearing the inside norm $j_{\lambda,R}$.

To evaluate his diagrams, read each printed array top line first, left to right (French diagrams). The lists below give the pair (lower hook, upper hook); let $C=(1,a)$, $M(d)=(d-a,d-1)$ and $N(d)=(d+1,d+a)$:

* $\mu$: $M(y),M(z),M(x)$;
* $\nu$: $C,(a+2,2a+1),C$;
* $\lambda$: $C,N(y),C,N(z),N(x),C$.

These follow from the arm and leg at each intersection; in $\lambda$ both have increased by one. Use the printed choices in the numerator arrays and the **opposite** choices in the last array, since the inside norm clears its denominator. Multiplying the selected hooks and summing with the 26 prescribed integer weights gives exactly the polynomial on the right of (5). This last polynomial identity is checked in two ways: §4's integer verifier specializes the three excess heights to zero and compares every coefficient; [the Lean module](../../lean/Conjectures/StanleyJackNearPieri.lean) proves the corresponding denominator-cleared identity over every commutative ring. The weighted number of lower choices in the first six slots minus that in the last six is zero. This proves both assertions of Conjecture 3.3. No conjectural rule is used to obtain (5).

The four spacing parameters enter only through $x,y$, which were left symbolic. For example at $x=y=a+1$ (the unexpanded window) the integral answer is $6a^4(a+2)(2a+1)(2a^2+11a+2)$. This example alone would not establish the rule at any other spacings. The [subsequent seven-parameter conjecture](https://arxiv.org/abs/2605.10608) also changes the second input shape and is not the assertion proved here.

**Reproduction.** Run `python3 -I verify.py` in this directory. In addition to the universal identities, it compares the reduction with cell-by-cell Pieri on diagrams with idle rows, nonconsecutive columns and repeated heights, and rejects a perturbed polynomial.

## 6. The Jack basis and Pieri bridge in Lean

Here is a second derivation of the Jack facts needed for (1)–(3). It constructs the basis in power coordinates. It does **not** infer orthogonality from distinct eigenvalues of a single operator: that argument would not handle all incomparable shapes.

**The two edge weights.** Work over $\mathbb Q(a)$, using $N$ rows, numbered **from the bottom starting at zero** in this section only. Write $p_i$ for the resulting nondecreasing row lengths, $x_i=ap_i+i$, and

$$
f(t)=1+\frac{a-1}{t(t-a)},\qquad B(t)=\frac{t+a}{t+1}.
$$

Move all rows of $S$ up or down by one, using weights at the starting diagram

$$
U(p,S)=\prod_{\substack{i<j\\i\in S,\ j\notin S}} f(x_j-x_i),\qquad
D(p,S)=\prod_{i\in S} B(x_i-a)
\prod_{\substack{i<j\\i\notin S,\ j\in S}} f(x_j-x_i).
$$

Invalid moves have zero weight by $f(1)=0$ and $B(-a)=0$. Write $M(p)=H'_p/H_p$. [Norm](../../lean/Conjectures/StanleyJackNorm.lean) and [Hooks](../../lean/Conjectures/StanleyJackHooks.lean) prove

$$
U(p,S)M(p+S)=M(p)D(p+S,S),\qquad U(p,S)=\psi_{(p+S)/p}.
$$

Indeed a cell of arm $r$ in row $j$ contributes $B(ar+j)$ if all lower rows reach it. Each missing row $i<j$ gives a correction $f(-(ar+j-i))$; these telescope to $B(ar+\ell)$ for the true leg $\ell$. Thus each pair $i<j$ contributes a product over $0\le r<p_j-p_i$, changing by at most one factor on an edge. Restricting this argument to unchanged rows gives the second equality.

**Exchange.** Let $\mathcal U_i,\mathcal D_j$ act on test functions by summing their values after one move of the indicated size with these weights. With $|p|+2i\le N$, [Operators](../../lean/Conjectures/StanleyJackOperators.lean) proves

$$
(\mathcal U_i\mathcal D_j F)(p)=
\sum_{k=0}^{\min(i,j)} V_k(\mathcal D_{j-k}\mathcal U_{i-k} F)(p),
\qquad V_k=\prod_{h=0}^{k-1} B(h).
$$

To see the main cancellation, fix the net changes, factoring out the path that makes the forced decreases then increases. The remaining choices are subsets of the positions $X$ of stationary rows. With $d=a-1$, put $f_c(t)=1+d/(t(t-c))$, $B_b(x)=1+d/(x-b)$. The remaining sum with a test $\phi$ on the number of rows moving both ways is

$$
Z_{c,b}(X,\phi)=\sum_{S\subseteq X}\phi(|S|)
\prod_{y\in S}B_b(y)\prod_{y\in S,z\in X\setminus S} f_c(z-y).
$$

The two orders use $(c,b)=(a,-1)$ and $(-a,a-1)$. [Recurrence](../../lean/Conjectures/StanleyJackRecurrence.lean) expands the sum on inserting a new position $x$ by partial fractions. Equal-position poles cancel by exchanging the two colours at $y$. Each remaining pair of poles $x=y\pm c$ multiplies the sum with $y$ deleted and the test shifted to $\phi(k+1)$. Its coefficient is invariant under $(c,b)\mapsto(-c,b+c)$:

$$
\frac{d}{c}\left(
\frac{B_b(y)\prod_{z\ne y} f_c(z-y)}{x-y-c}
-\frac{B_b(y-c)\prod_{z\ne y} f_c(y-z)}{x-y+c}
\right).
$$

For tests supported through degree $m$, a tail of positions $0,\ldots,m-1$ kills the boundary pole $x=b$ and all residues for deleting interior tail positions. Deleting the top tail position also lowers the required degree by one. On the tail alone the two sums are $\sum V_k\phi(k)$ and $\phi(0)$. Thus [Exchange](../../lean/Conjectures/StanleyJackExchange.lean) obtains the identity by induction. [Block](../../lean/Conjectures/StanleyJackBlock.lean) handles padding and sums over all net changes.

**Isometry to the defining scalar product.** Divide power coefficients by $(-1)^{n+\ell(\rho)}/z_\rho$, the coefficient of $p_\rho$ in $e_n$ (proved by Newton's identities in [Specialize](../../lean/Conjectures/StanleyJackSpecialize.lean)). In the new coordinates the scalar measure is $a^{\ell(\rho)}/z_\rho$. Elementary multiplication by $e_j$ sums over deletions of a submultiset of weight $j$, distinguishing equal occurrences. Its adjoint appends a partition of weight $j$ with this measure. Marking a cycle proves the exact product-measure rule for splitting a multiset in [Mass](../../lean/Conjectures/StanleyJackMass.lean); splitting the newly appended cycles gives precisely the same exchange, with $V_k=\langle e_k,e_k\rangle_a$.

Start both spaces at the empty partition. Apply $\mathcal D_j$ on diagrams simultaneously with elementary multiplication on power coordinates, allowing linear combinations. The exchange moves an adjoint through any such word to the vacuum. Consequently [Gram](../../lean/Conjectures/StanleyJackGram.lean) proves that the diagram pairing with weights $1/M(p)$ coincides with Stanley's power-sum pairing in each degree $n$ with $2n\le N$.

**Individual diagrams.** [Lift](../../lean/Conjectures/StanleyJackLift.lean) constructs the vector supported at $p$ with value $M(p)$. Remove the first column and apply the creator of its height. Restoring the top set of rows has up weight one; every other placement is strictly dominated and is eliminated inductively. This gives triangularity in elementary products indexed by columns: multiplying by a column of height $j$ increases total exponent on any $k$ variables by at most $\min(j,k)$. [Pieri](../../lean/Conjectures/StanleyJackPieri.lean) now gives pairwise orthogonality, norm $M(p)$, the scalar against $e_iP_p$ for **every** output, the cellwise hook formula on a vertical strip, and norm $H_pH'_p$ after scaling by $H_p$. There is no degree cutoff: one chooses sufficiently many padded rows.

[Support](../../lean/Conjectures/StanleyJackSupport.lean) checks the prefix-sum bounds on the monomial support over every finite alphabet. For normalization, put

$$
w_i=\prod_{j\ne i}\left(1-\frac{1}{x_i-x_j}\right).
$$

The one-box down operator on $1/H$ contributes $x_iw_i/H_p$ from row $i$, including zero from every nonremovable row. Partial fractions of $\prod_i(1-1/(t-x_i))$ give $\sum_i x_i w_i=\sum_i x_i-\binom N2=a|p|$. [Integral](../../lean/Conjectures/StanleyJackIntegral.lean) uses this recurrence to prove coefficient one at $p_1^n$ after scaling. This is the normalization in the source: only $p_1^n$ can give a squarefree term, and gives each such term $n!$ times. Thus the construction uses an orthogonal, dominance-triangular family in the defining power-sum scalar product. It does not impose Pieri, a norm formula or a positivity hypothesis on that family.

**Application to the window.** [TwoStep](../../lean/Conjectures/StanleyJackTwoStep.lean) proves the two-step formula for the scalar product with the near-column input (1) and arbitrary endpoints. For a vertical strip, [Strips](../../lean/Conjectures/StanleyJackStrips.lean) reduces the ratio sum to

$$
\sum_{t\in S}\prod_{j\in S\setminus\{t\}} f(x_t-x_j).
$$

Indeed the two up weights for the path with last row $t$ equal the single up weight times the indicated product; illegal intermediate shapes contribute zero. For a rook strip, [Outside](../../lean/Conjectures/StanleyJackOutside.lean) factors the exterior hook ratios directly on the diagrams. In particular for the three corners, [Mickler](../../lean/Conjectures/StanleyJackMickler.lean) proves the identity of §5 **for the scalar product itself**, with the squared norm and outside factor in the denominator and the 26 literal fractions and weight zero on the other side. [Spacings](../../lean/Conjectures/StanleyJackSpacings.lean) constructs examples for every quadruple, in addition to the statement for every admissible pair of diagrams.

## 7. Other Lean certificates and scope

**Power sums and a family of integral scalar products.** [Power](../../lean/Conjectures/StanleyJackPower.lean) uses vectors indexed by partitions of each degree, with the scalar product in §1. [Product](../../lean/Conjectures/StanleyJackProduct.lean) multiplies them by multiset union of power-sum indices. [Specialize](../../lean/Conjectures/StanleyJackSpecialize.lean) proves that this is multiplication on specialization to any finite alphabet and identifies the elementary vector $((-1)^{n+\ell(\rho)}/z_\rho)_{\rho\vdash n}$ with Mathlib's elementary symmetric polynomial by Newton's identities.

The two bottom shapes in dominance order have triangular span generated by $e_m$ and $e_{m-1}p_1$: the latter consists of the near-column monomial symmetric function plus $m e_m$. Normalization is coefficient one at $p_1^m$, since no other power-sum monomial gives a squarefree term, and this one gives each such term $m!$ times. [Hook](../../lean/Conjectures/StanleyJackHook.lean) proves (1) is the unique normalized vector in this span orthogonal to $e_m$ over $\mathbb Q(a)$, and computes its squared norm. These proofs use part-removal identities in the scalar product, not the general Pieri rule.

Put $R_j=\prod_{i=0}^{j-1}(a+i)$. For all $n,r\ge0$, `Power.integral_product` gives the following instance directly, with an explicit lift to $\mathbb N[a]$:

$$
\langle J_{1^n}J_{(2,1^r)},J_{(2,1^{n+r})}\rangle_a
=(n+r)!(a+n+r+1)R_n\,a(2a+r)R_r .
$$

Indeed pairing against $e_m$ multiplies under products, and pairing against $e_{m-1}p_1$ obeys the product rule because the multiplicity of the part $1$ adds under multiset union. [Dual](../../lean/Conjectures/StanleyJackDual.lean) proves the signed power-sum transformation laws and the corresponding polynomial lift for all three shapes transposed. Its independent near-row criterion uses the top two monomial coordinates: the coefficient of $m_{(m)}$ is the sum of all power coordinates, and that of $m_{(m-1,1)}$ is their sum weighted by the multiplicity of $1$. These are independent extremal Gram calculations, separate from the construction in §6.

**Three arbitrary column groups.** [Three](../../lean/Conjectures/StanleyJackThree.lean) and [ThreePositive](../../lean/Conjectures/StanleyJackThreePositive.lean) give a second certificate for the $K_3$ line of the table, without the 4,006-term expansion. Write $b=a-1$, $\Delta=p_i-p_j$, $P_{ij}=(\Delta+v_i)(\Delta-v_j)$, $A_{ij}=P_{ij}+bh_j$, $Q_{ij}=A_{ij}+bv_i$. Using $(\Delta+v_i)(\Delta-h_j)(\Delta-b)=\Delta A_{ij}+bh_jv_i$ at each incident edge gives, after cancellations,

$$
K_3=\sum_{(i,j,k)} h_i h_j v_j v_k Q_{ij} A_{ik} P_{jk}
-b^2 h_1 h_2 h_3 v_1 v_2 v_3
\left(\sum_{i<j}P_{ij}+(b+m)\sum_i v_i\right),
$$

where the first sum is over the six permutations. For $g$ the gap between the two intervals (so $g=x_{ij}-v_j$ for $i<j$), $Q_{ij}=(g+b)(g+v_i+h_j)$ and $A_{ij}=gv_i+(g+b)(g+h_j)$. The two terms joining the extreme groups and the four joining neighbors absorb the subtraction by splitting $b^2=1-2a+a^2$. The proof works in any subsemiring containing the excess heights, excess gaps and $a$. [Kernel](../../lean/Conjectures/StanleyJackKernel.lean) applies it in $\mathbb Q(a)$ with the image of $\mathbb N[a]$; [Runs](../../lean/Conjectures/StanleyJackRuns.lean) also verifies the telescoping from the indicated cell products of §3.

**Mickler's table.** [Window](../../lean/Conjectures/StanleyJackWindow.lean) evaluates the same words as weights, fractions and norm-cleared diagrams. [Cells](../../lean/Conjectures/StanleyJackCells.lean) proves `Window.fourSpacings`: the cellwise Pieri expression scaled by $H_\mu/H_\lambda$ and divided by $F_R$ equals the 26 fractions, and the weight is zero. This uses all four independent natural spacings and arbitrary outside cells described by arm, leg and affected row/column.

## 8. Lean positivity theorems

**Scope.** In addition to the window rule, Lean verifies Stanley positivity for **both** hooks at ordinary LR multiplicity at most **three**, and **all** products by $J_{21},J_{31},J_{211}$, with no bound on the other partition. The four-group calculation below is independent of the sparse expansion in §4.

The general statements are [Exchange.near_products](../../lean/Conjectures/StanleyJackNearProducts.lean), [Exchange.j21](../../lean/Conjectures/StanleyJackSmall.lean) and [Exchange.j211 and Exchange.j31](../../lean/Conjectures/StanleyJackFourBoxes.lean), in the §6 model. Use $r=m-2$ and $N\ge 2(n+m)$ with $n=|\mu|$; other output degrees are zero by homogeneity. The conclusion is membership in the image of $\mathbb N[X]$ in $\mathbb Q(a)$. Here are details of the reductions.

* [Bands](../../lean/Conjectures/StanleyJackBands.lean) uses zero-based columns. Put $b(c)=\#\{i:\lambda_i\le c\}$ and $e(c)=\#\{i:\mu_i\le c\}$. In bottom-first indexing the group in column $c$ occupies exactly $[b(c),e(c))$, and its position is $ac+b(c)$ (an irrelevant common translation of §2). [Groups](../../lean/Conjectures/StanleyJackGroups.lean) kills all nonbottom rows by $f(1)=0$, then telescopes the products for the survivors. [Bulk](../../lean/Conjectures/StanleyJackBulk.lean) selects precisely the lower and upper factors of (2) in the two endpoint rows. The predicate $\mathtt{Leaves}(v,u)$ supplies a positive polynomial $w$ with $v=wu$. [Column](../../lean/Conjectures/StanleyJackColumn.lean) proves this for the actual scalar and the kernel for **any number of groups**. It then identifies the first three kernels with the certificates above. [Double](../../lean/Conjectures/StanleyJackDouble.lean) implements the direct cancellation of §1 for every nonvertical output.
* [Complete](../../lean/Conjectures/StanleyJackComplete.lean) pads arbitrary partitions by zeros and sorts their parts. This gives enough mutually orthogonal vectors to span the power coordinates. [NearShape](../../lean/Conjectures/StanleyJackNearShape.lean) identifies (1) with the general integral vector: apply the strip calculation to the empty input. One column gives $K_1=0$; any other nonzero output must be a column plus a second cell in the top row. Completeness and the coefficient at $p_1^m$ fix the vector.
* [Schur](../../lean/Conjectures/StanleyJackSchur.lean) uses the ordinary Schur specialization $P_\rho(1)=s_\rho$. It specializes the **monic structure constant**, before counting any groups. Every specialization carries a polynomial fraction with denominator nonzero at one. In particular we use the hook products for the legal edge, not the potentially singular pairwise formula. Every surviving group contributes one, yielding $t-1$. [Classical](../../lean/Conjectures/StanleyJackClassical.lean) uses the equivalent integral normalization: $\mathtt{LR}$ specifies the value at one of the scalar as the multiplicity times the three ordinary hook products, including $r!(r+2)$ for either near-hook.

### Conjugation without a duality assumption

Write $J_q^*$ for the power vector obtained from $J_q$ by substituting $a^{-1}$ and multiplying its coordinate at $\rho$ by $a^{n-\ell(\rho)}(-1)^{n+\ell(\rho)}$, $n=|q|$. The scalar product of two such vectors is $a^{2n}$ times the original pairing at $a^{-1}$. In the pairing of **one** original vector with one transformed vector the measure on the elementary coordinates from §6 becomes $(-1)^{\ell(\rho)}/z_\rho$ up to a common factor. Thus the cycle exchange of §6 applies with parameter $-1$: its contraction weights vanish in degrees above one.

For an elementary word of degrees $i$ count $\sum_i\min(i,k)$, with repetitions. A triangular vector at $q$ is a linear combination of words with this count at most the sum of the first $k$ rows of $q$. [Budget](../../lean/Conjectures/StanleyJackBudget.lean) applies a signed annihilator of degree $j$: the same bound still works at $k$, and the bound **minus** $j$ works at $k-1$ for $k>0$, since at most one unit can be contracted from each generator.

If the cross pairing at $p,q$ is nonzero, [Crossing](../../lean/Conjectures/StanleyJackCrossing.lean) finds a surviving word on the first side whose shape $u$ is dominated by $p$. Every bound on the second side at $k$ must cover $\sum_i\min(u_i,k)$: adding a column of height $j$ to $u$ changes this clipped sum to the maximum of the old sum and the old clipped sum at $k-1$ plus $j$. This is exactly the two-bound induction above. By [Cap](../../lean/Conjectures/StanleyJackCap.lean), that sum is at least the sum of the first $k$ rows of $p'$. Hence $p'\le q$. Induct in dominance on $q$: for $p'<q$ the vector at $p$ is already the transform of the vector at $p'$, and orthogonality kills its pairing with $J_q^{\ast}$. Only $p=q'$ survives, and normalization gives $J_q^{\ast}=J_{q'}$ in [Conjugate](../../lean/Conjectures/StanleyJackConjugate.lean).

[Growth](../../lean/Conjectures/StanleyJackGrowth.lean) bounds the rational degree at infinity of the scalar by twice the output size: each factor $f(x)$ is bounded since both $x,x-a$ have nonnegative degree and at least one has degree one. [Reflection](../../lean/Conjectures/StanleyJackReflection.lean) therefore reverses an actual natural polynomial with enough room. Specialization at one commutes with parameter inversion; comparison of the specialized norms gives equality of the ordinary hook products under conjugation, and thus the same LR multiplicity.

### Four singleton groups

[Four](../../lean/Conjectures/StanleyJackFour.lean) clears the Vandermonde $V=\prod_{i<j}x_{ij}$ in the singleton case. [RookCheck](../../lean/Conjectures/StanleyJackRookCheck.lean) forms the two nonnegative circuits $A,B$ in $VK_4=a^3(A-B)$ directly from the six pairs of gaps. It computes a quotient and checks $A=B+VQ$ with $Q$ nonnegative in $a,w_1,w_2,w_3$. Here the check uses no supplied coefficient list:

* Index a monomial of exponents $(i,j,k,l)$ by $i+21(j+10(k+13l))$. [Circuit](../../lean/Conjectures/StanleyJackCircuit.lean) verifies bounds making this injective, and evaluates each circuit at powers of $2^{64}$ indexed this way. Total coefficients below $2^{64}$ preclude carries.
* [Digits](../../lean/Conjectures/StanleyJackDigits.lean) proves that a bitwise submask selects a submultiset of monomials. The mask for $Q$ is built from four geometric sums with exponent limits $(13,6,8,6)$ and coefficient $2^{30}-1$. The numerical equality, the mask test and the bounds together recover an equality of formal sums. No sign is inferred from the size or divisibility of a packed integer.

[FourSign](../../lean/Conjectures/StanleyJackFourSign.lean) substitutes the actual excess spacings and cancels the nonzero Vandermonde. For size four, this is the only case not already handled by at most three groups or a nonvertical output.

### Four arbitrary groups

Here is the division-free circuit used for the last line of the table. Read the groups in order of **increasing** position $p_i$, with $q_i=p_i+v_i$. Split into two pairs; on the right, reflect the intervals by exchanging $p,q$ and changing signs. Thus, for each pair, the first interval is outermost and the second is adjacent to the central gap $c$. Write $b=a-1$. Given outer and inner heights $h,k$ and internal gap $g$, set

$$
u=b+h,\quad v=b+k,\quad H=h+k,\quad e=g+b,\quad
L=u+g,\quad R=g+v,\quad W=L+v,\quad D=ugvW .
$$

Here $D$ refers to the pair only. [Twins](../../lean/Conjectures/StanleyJackTwins.lean) computes the scaled sum $Y=D\sum T_i$ within either orientation of the pair, two moments $X,Z$, and the pair kernel $K$:

$$
\begin{aligned}
X_0&=h(g+k)ev,\quad Z_0=k(g+h)eu,\quad X=WX_0,\quad Z=WZ_0,\\
Y&=Hugv+X_0+Z_0,\qquad K=(b+H)Y-HD=hke(H+e)(u+v).
\end{aligned}
$$

In left orientation the outer and inner weights are $O,I$ with $DIL=Z$. In right orientation call the inner and outer weights $C,F$ with $DFR=X$. The cross interaction with a point at distance $t$ beyond the inner end is

$$
\left(1+\frac{bh}{(t+W)(t+R)}\right)
\left(1+\frac{bk}{(t+v)t}\right)
=1+b\left(\frac C t+\frac F{t+R}-\frac O{t+W}-\frac I{t+v}\right).
$$

[Rays](../../lean/Conjectures/StanleyJackRays.lean) proves this by clearing denominators. Use primes for the second pair. Apply the primed interaction at $c+W,c+v$ weighted by $O,I$, and the unprimed one at $c,c+R'$ weighted by $C',F'$. The mixed products of $O,I$ with $C',F'$ cancel. Put

$$
\begin{aligned}
r&=c+R,\quad s=c+R',\quad t=c+R+R',\quad M=crst,\\
p&=c+W+W',\quad x=c+v+W',\quad y=c+W+v',\quad z=c+v+v',\quad N=pxyz.
\end{aligned}
$$

The four-group denominator is $DD'MN$. [Join](../../lean/Conjectures/StanleyJackJoin.lean) combines the remaining terms using the two moments, obtaining

$$
\begin{aligned}
A&=t(rY-X)(sY'-X')+cXX',\\
B&=z(xY+Z)(yY'+Z')+pZZ',\\
K_4&=(KD'+DK'+HDY'+H'D'Y)MN\\
&\quad +b(b+H+H')(AN-BM).
\end{aligned}
$$

[Ends](../../lean/Conjectures/StanleyJackEnds.lean) matches this expression with (3), including all orientations, by writing each height and gap as one plus its excess.

[Slabs](../../lean/Conjectures/StanleyJackSlabs.lean) splits this signed expression in the **excess** $c-1$. The two quartics $M,N$ and cubics $A,B$ give just nine coefficients by convolution. This is a polynomial identity, not interpolation. Each coefficient still has seven independent variables.

[Compress](../../lean/Conjectures/StanleyJackCompress.lean) represents a signed circuit abstractly by two multisets of monomials, positive and negative. Use mixed radices for $a$, the two outer excess heights, the right excess gap, the right inner excess height, the left excess gap and the left inner excess height, from least to most significant. The circuit itself supplies exponent bounds by taking maxima on addition or subtraction and sums on multiplication. The common box has $14\cdot6\cdot6\cdot7\cdot10\cdot7\cdot10=2{,}469{,}600$ slots. Setting every variable and constant to one and replacing subtraction by addition bounds the total number of terms in each slice, counting multiplicities before cancellation, by less than $2^{41}$.

[Check](../../lean/Conjectures/StanleyJackCheck.lean) evaluates each signed circuit on powers of $2^{42}$, requiring a nonnegative difference with the high bit clear in every slot. [Mask](../../lean/Conjectures/StanleyJackMask.lean) proves this suffices: when adding that difference to the negative multiset's packed value, each digit of both summands is below $2^{41}$, so even allowing one incoming carry the sum stays below $2^{42}$. Thus the positive multiset dominates the negative digit by digit. Injectivity within the exponent box recovers dominance for the original monomials. This check uses no precomputed coefficient data. [Quartet](../../lean/Conjectures/StanleyJackQuartet.lean) applies it to the actual strip kernel and hence the scalar product.
