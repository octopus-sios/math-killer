# Log-concavity on arbitrarily dilated tree zonotopes

**Result.** The log-concavity question in Colin Defant, [*Log-Concavity in Narayana Transforms and Stack-Sorting Fibers*](https://arxiv.org/abs/2611.13479v2), Further Directions, “Beyond Binary Nestohedra” (question `ques:dilatedTrees`), has an affirmative answer. Real-rootedness is not addressed here.

For a tree on $[r]$, take positive integers $a_v,m_e$ and set $P=\mathbf a+\sum_e m_e\Delta_e$, where $\Delta_{\{u,v\}}$ joins the standard basis vectors at $u$ and $v$. Then

$$
\sum_{\mathbf q\in P\cap\mathbb Z^r}\prod_v N_{q_v}(x),
\qquad
N_q(x)=\sum_{b=1}^q \frac1q\binom qb\binom q{b-1}x^b,
$$

has log-concave coefficients with no internal zeros.

The proof treats each edge as a divided difference. In a Chebyshev basis this becomes an operation on matrices. Two different products recover opposite halves of its matrix. The key is that at their junction the required Hessian is obtained by **subtracting a positive semidefinite matrix**.

## Coefficient tools

Call a homogeneous polynomial with nonnegative coefficients **DL** if its factorial normalization $\sum_\alpha c_\alpha X^\alpha/\alpha!$ is Lorentzian. We use Brändén and Huh, [*Lorentzian polynomials*](https://arxiv.org/abs/1902.03719), in particular the support–Hessian characterization and Corollary 3.8. Explicitly, the conditions for DL are:

* the support is M-convex (if one vector exceeds another in one coordinate, a unit can be exchanged with a deficit coordinate, keeping both vectors in the support);
* each matrix $(c_{\alpha+e_i+e_j})_{ij}$ for $\alpha\ge 0$ of total degree two less than that of the polynomial has at most one positive eigenvalue. Missing coefficients are zero.

Indeed, these are exactly the Hessians after differentiating the normalization. In two variables the conditions give ordinary log-concavity with no internal zeros.

We detail the closure rules used below.

1. Restricting one exponent to an interval preserves DL. The exchange property persists, and in a tested matrix either we zero a row and its column, zero a diagonal entry, leave the matrix unchanged, or keep only entries in one row and its column (possibly just the diagonal or nothing). Zeroing a row and column amounts to taking a principal submatrix and adjoining zero. Zeroing a diagonal entry subtracts a positive semidefinite matrix. A matrix supported on a single row and its corresponding column vanishes as a quadratic form on a hyperplane. Each operation therefore preserves the bound of one positive eigenvalue. In particular, homogeneous sums with coefficients one and individual upper bounds are DL, starting from the unrestricted sum whose normalization is a power of a linear form up to scale.
2. Removing a common monomial preserves DL by differentiation of the normalization. Coefficient extraction in any subset of variables follows by restriction and removal.
3. Ordinary products, even in shared variables, preserve DL. This is exactly Brändén–Huh, Corollary 3.8. In particular we can multiply by a monomial.

## A matrix for multiplication

Work over $\mathbb R[x,y]$ with $A=x+y$, $B=xy$. Define monic polynomials in $X$ by

$$
U_{-1}=0,\qquad U_0=1,\qquad U_{i+1}=XU_i-BU_{i-1}.
$$

The recurrence gives, by induction,

$$
U_iU_j=\sum_{k=0}^{\min(i,j)}B^k U_{i+j-2k},
\qquad
\frac{U_l(X)-U_l(Y)}{X-Y}=\sum_{i+j=l-1}U_i(X)U_j(Y).
$$

For the second identity one may also subtract the two generating functions $1/(1-Xs+Bs^2)$ and $1/(1-Ys+Bs^2)$.

Write $E$ for extraction of the $U_0$ coefficient. Thus $E(U_i U_j)=\mathbf 1_{i=j}B^i$. Also

$$
E\big((A+X)^b\big)=\sum_{k=0}^{\lfloor b/2\rfloor} \binom b{2k} C_k B^k A^{b-2k},
\qquad C_k=\frac1{k+1}\binom{2k}k.
$$

Indeed $XU_i=U_{i+1}+BU_{i-1}$ counts up/down steps constrained to nonnegative heights, with a factor $B$ per down step. At $y=1$ the displayed formula is $N_{b+1}(x)/x$ by Defant's Narayana gamma expansion (see `SOURCE.tex`).

For homogeneous $F=\sum_i f_i U_i$ let $K_F(h,j)$ be the coefficient of $U_h$ in $FU_j$. Put $f_i=0$ outside the index range. For $h,j\ge 0$,

$$
K_F(h,j)=\sum_{k=\max(0,j-h)}^j B^k f_{h-j+2k}.
$$

We track the property that for **every** $M\ge0$ the polynomial

$$
S_M(F)=\sum_{j=0}^M\sum_{h\ge0} K_F(h,j) z^h w^{M-j}
$$

is DL. Its degree is $M+\deg F$, since $K_F(h,j)$ is homogeneous of degree $\deg F+j-h$ when nonzero. Taking $M=0$ shows that every $f_i$ has nonnegative coefficients.

* The property holds for $1$ and $A+X$. For $1$ the sum is $\sum_{j=0}^M z^j w^{M-j}$. For $A+X$ the symbol consists of all monomials of degree $M+1$ with $x,y$ exponents at most one and $w$ exponent at most $M$, each once.
* It is closed under multiplying two such $F,H$. Indeed $K_{FH}=K_F K_H$. In $S_L(F)(z,t)S_M(H)(t,w)$ take the coefficient of $t^L$, with $L\ge M+\deg H$. All intermediate heights are then covered. The coefficient tools apply, since the coefficient of $t^L$ precisely contracts matching intermediate heights.
* In particular both $\sum_i f_i w^i$ and $\sum_i B^i f_i z^{L-i}$ are DL for $L\ge\deg F$, using $S_0(F)$ and the coefficient at height zero in $S_L(F)$, respectively, and renaming variables.

## Passing a dilated edge

Suppose $F$ has the property, degree $d$, and $f_0$ has all monomials of degree $d$ in $x,y$ with positive coefficients. Set $R=(A+X)^{m+1}=\sum_i r_i U_i$ and

$$
G(Y)= E_X\left(F(X)\frac{R(X)-R(Y)}{X-Y}\right)
=\sum_n g_n U_n(Y),\qquad
g_n=\sum_{i=0}^d B^i f_i r_{i+n+1}.
$$

We claim $G$ has the property. Its degree is $D=d+m$. For $0\le n\le m$, $g_n$ has every monomial of degree $D-n$, by the $i=0$ term: $r_{n+1}$ contains a positive multiple of $A^{m-n}$ just from taking $n+1$ up steps and no down steps. Higher $g_n$ vanish.

Consequently the support of $S_M(G)$ is all vectors $(a,b,h,u)$ of nonnegative integers of sum $D+M$ satisfying

$$
a,b\le D,\qquad u\le M,\qquad M-m\le h+u\le M+m.
$$

Indeed $j=M-u$, and for $|h-j|\le m$ every monomial divisible by $B^{\max(0,j-h)}$ of degree $D+j-h$ occurs, using the first term of $K_G(h,j)$. For clarity, $a+b=D+j-h$, so $a,b\ge\max(0,j-h)$ is equivalent, for nonnegative $a,b$, to $a,b\le D$. These bounds give M-convexity: exchange within either block $(a,b)$ or $(h,u)$ if a deficit exists there; otherwise the block has strictly larger sum, so an exchange with the other block works.

To check the matrices, define two DL polynomials by the following products, using the notation $[\,\cdot\,]_{\ge0}$ to drop negative powers of the indicated variable:

$$
P_+=\left[z^{-d-1}\left(\sum_i B^i f_i z^{d-i}\right)S_M(R)\right]_{z\ge0},
\qquad
P_-=\left[w^{-d}\left(\sum_i f_i w^i\right)S_{M+d+1}(R)\right]_{w\ge0}.
$$

These use only multiplication, interval restriction and monomial removal. For $h\ge0$ and $j\le M$ write $[h,j]$ for the coefficient at $z^h w^{M-j}$, retaining $x,y$. Directly,

$$
[h,j]P_+=\sum_i B^i f_i K_R(h+i+1,j),\qquad
[h,j]P_-=\sum_i f_i K_R(h,j+i+1),
$$

where a negative column index gives zero. For $P_+$ this is $K_G(h,j)$ whenever $h\ge j\ge 0$. This follows by using the sum from $k=0$ to $j$ in the matrix formula. The second satisfies

$$
[h,j]P_-=
\begin{cases}
B K_G(h,j),&0\le h\le j,\\
B K_G(h,j)+\sum_i B^i f_i r_i,&h=j+1,\quad j\ge-1,
\end{cases}
$$

where $K_G(h,-1)=0$. Indeed in the first case set $k=i+1+l$ in $K_R(h,j+i+1)$, giving $j-h\le l\le j$. In the second case the same sum for $0\le l\le j$ occurs together with the extra term $k=i$, even for $j=-1$.

Now fix a matrix index $\alpha=(a,b,h,M-j)$ for $S_M(G)$. Its entries use differences of height and column from $h-j$ to $h-j+2$.

* If $h-j\ge0$, the whole matrix agrees with that for $P_+$ (negative columns vanish for both).
* If $h-j\le-1$, compare with the matrix for $P_-$ at $\alpha+(1,1,0,0)$, accounting for $B$. Indeed, $P_-$ has degree $M+D+2$, whereas $P_+$ and $S_M(G)$ have degree $M+D$. For $h-j\le-2$ the matrices agree. At $h-j=-1$ the only discrepancy comes when both increments are from $\{z,w\}$ (including repetitions). The matrix for $P_-$ exceeds the required one by

$$
\left([x^{a+1}y^{b+1}]\sum_i B^i f_i r_i\right)
(e_z+e_w)(e_z+e_w)^{\mathsf T}.
$$

This is positive semidefinite, so subtracting it cannot increase the number of positive eigenvalues. This proves the claim at the junction as well as on both sides.

## Evaluation on the tree

Root the tree arbitrarily. At each vertex $v$ multiply $(A+X_v)^{a_v-1}$ by all polynomials passed from its children, and pass the result through its parent edge by the operation above with $m=m_e$. Each vertex product satisfies the symbol property, and its coefficient at height zero has full support because it contains the product of the height-zero coefficients. This proves the induction hypotheses from the leaves upwards.

Extract height zero at the root. This is DL by coefficient extraction. By linearity in each distinct variable, it equals

$$
\left(\prod_v E_{X_v}\right)
\left[
\prod_v (A+X_v)^{a_v-1}
\prod_{e=\{u,v\}}
\sum_{i=0}^{m_e}(A+X_u)^i(A+X_v)^{m_e-i}
\right].
$$

The edge choices are in bijection with $P\cap\mathbb Z^r$: any point uses real splits in $[0,m_e]$, and at a leaf the split is forced by its coordinate minus its base. For an integer point this is integral, so subtract the edge contribution and delete the leaf; induction gives existence and uniqueness of the integer splits. Conversely all integer splits plainly work.

Hence at $y=1$ the bivariate DL output is exactly the polynomial in the question divided by $x^r$. Its coefficient sequence is log-concave with no internal zeros. Restoring the monomial preserves both conclusions.
