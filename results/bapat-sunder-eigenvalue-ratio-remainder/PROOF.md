# A bounded remainder for the Bapat–Sunder eigenvalue ratio

For a real or complex correlation matrix $A$ of order $n$, put
$F_{ij}=a_{ij}\operatorname{per} A(i,j)$, where $A(i,j)$ deletes row $i$
and column $j$. Write $b_{\mathbb K}(n)$ for the supremum of
$\lambda_{\max}(F)/\operatorname{per} A$ over these matrices over $\mathbb K$.

**Theorem.** With natural logarithms,

$$
 b_{\mathbb R}(n)=\tfrac12\log n+O(1),
 \qquad b_{\mathbb C}(n)=\log n+O(1).
$$

The lower bounds already hold at ranks three and two respectively.
This answers the first question in “Open problems” of
[Anonymous, *Sharp logarithmic growth of the Bapat–Sunder eigenvalue ratio*,
Evidence Press, 0.1.0-candidate (2026)](https://doi.org/10.5281/zenodo.24509057)
(henceforth EP). **It does not settle the second question**, the least
order of a real violation, raised in
[Chalmers, §2](https://arxiv.org/abs/2611.23269v2).

> **Prior-art & Lean 4 scope note (2026-12-12):** **Zixuan He** (Dec 3, 2026, [Zenodo 24797752](https://zenodo.org/records/24797752)) already claims the unrestricted real bounded-remainder theorem $b_{\mathbb R}(n) = \tfrac{1}{2}\log n + O(1)$ with rank-three lower witnesses for all sufficiently large $n$, predating our Dec 12 work; **no novelty is claimed on the real theorem**. This entry provides an end-to-end **Lean 4 formalization** (`BapatSunder.eigen_two_fields` in [`BapatSunderRatio.lean`](../../lean/Conjectures/BapatSunderRatio.lean)) covering **both** real ($\gamma = 1/2$) and complex ($\gamma = 1$) fields with genuine eigenvalues for all $n \ge 160000^2$ (rank assertions and minimum real violation order are outside the Lean statement).

EP proved the upper bounds with bounded error and the lower bounds
with $O(\log\log n)$ error. We use its polynomial representation,
equatorial lift and concentric circles. The change is to put $2j$ points
on circle $j$ and move its radius slightly outwards at both ends of
the range. This controls the product in a projective integral even when
the number of lifted points is proportional to $n$. We keep a whole
polynomial in the numerator instead of just its constant term: its main
part is a multiple of the denominator polynomial. Thus we do not need
the latter to have norm nearly one.

## Polynomial identities and the upper bounds

Let $A$ be the Gram matrix $(v_i^*v_j)$ of nonzero vectors. Normalizing
the vectors multiplies both $F$ and the permanent by the same positive
factor, since each permutation uses each row and column once. For the
linear forms $\ell_i(Z)=v_i^{\mathsf T}Z$, put

$$
 P=\prod_i\ell_i,\qquad
 Q_p=\sum_i x_i v_{ip}\prod_{k\ne i}\ell_k .
$$

In the squared norm $\|f\|^2=\mathbb E|f(Z)|^2$ for independent standard
complex Gaussians (density $\pi^{-1}e^{-|z|^2}$), monomials are orthogonal
with squared norms $\alpha!=\prod_i\alpha_i!$ by polar integration.
Consequently

$$
 \operatorname{per} A=\|P\|^2>0,\qquad x^*Fx=\sum_p\|Q_p\|^2.
 \tag{1}
$$

Indeed the inner product of two products of linear forms sums products
of their pairwise inner products over bijections: expanding in coordinates,
each matching multiplicity profile $\alpha$ admits exactly $\alpha!$
coordinate-preserving bijections. Apply this also to the products with
one factor omitted from each side. In particular $F$ is positive semidefinite.

Here is the upper-bound argument of EP, §2, for completeness.
For $E\subseteq\{1,\ldots,n\}$ multiply the principal block on $E$
by a variable $t$. The permanent polynomial has nonnegative coefficients:
for terms with $k$ rows of $E$ mapping outside, let $I,J$ be the sets of
outgoing rows and incoming columns in $E$, and $K,L$ their counterparts
in the complement $D$ (outgoing rows $K$, incoming columns $L$). All four
sets have size $k$. The coefficient of $t^{|E|-k}$ is

$$
 \sum_{I,J,K,L}
 U_{IJ} V_{KL} C_{IL}\overline{C_{JK}},
$$

where $U_{IJ}=\operatorname{per} A[E\setminus I,E\setminus J]$,
$V_{KL}=\operatorname{per} A[D\setminus K,D\setminus L]$ and
$C_{IL}=\operatorname{per} A[I,L]$. This follows by matching independently
in the four blocks. Both $U,V$ are Gram matrices by the product identity,
so the sum is nonnegative: it is the quadratic form of
$U^{\mathsf T}\otimes V$ on the entries of $C$, indexed by $(J,K)$ on
the conjugated side and $(I,L)$ on the other. Thus the derivative at $1$
is at most $|E|\operatorname{per} A$, i.e.
$\|F^{1/2}\mathbf 1_E\|^2\le |E|\operatorname{per} A$.

Given $y\ge0$, order its entries decreasingly and write it as the sum of
indicators of its first $j$ entries with coefficients $y_j-y_{j+1}$
($y_{n+1}=0$). By the triangle inequality and Cauchy–Schwarz,

$$
 \frac{\|F^{1/2}y\|}{\sqrt{\operatorname{per} A}}
 \le\sum_j y_j(\sqrt j-\sqrt{j-1})
 \le\|y\|\sqrt{d_n},\qquad
 d_n=\sum_{j=1}^n(\sqrt j-\sqrt{j-1})^2
 \le 1+\tfrac14\sum_{j=1}^{n-1}\frac1j .
$$

Split an arbitrary vector into positive and negative parts (of both
real and imaginary parts over $\mathbb C$). The parts' squared norms
sum to the original squared norm. Applying the triangle inequality and
Cauchy–Schwarz again gives $b_{\mathbb R}(n)\le 2d_n$ and
$b_{\mathbb C}(n)\le4d_n$.

## Circles and their lifts

Take $n$ sufficiently large. Fix $\delta=10^{-9}$ and $J=\lfloor\delta\sqrt n\rfloor$.
For each integer $2\le j\le J$ use all $2j$ points $c_i=r_j\xi$ with
$\xi^{2j}=1$, where

$$
 r_j=j\exp(100/j+10^4 j^2/n).
$$

Write $S=J(J+1)-2$ for the number of points and $M=n-S>S$. Use test
entries $x_i=\operatorname{Re}(1/c_i)$ in the real case and
$x_i=1/\overline{c_i}$ in the complex case, with $M$ other entries zero.
Since the inverse squares of the roots of unity on each circle sum to zero,

$$
 L:=\sum_i x_i/c_i=\|x\|^2
 =\gamma\sum_{j=2}^J\frac{2j}{r_j^2}
 =\gamma\log n+O(1),\qquad
 \gamma=\begin{cases}1/2&\text{real},\\1&\text{complex}.\end{cases}
 \tag{2}
$$

Indeed $1-e^{-u}\le u$ for $u\ge0$, so replacing $r_j$ by $j$ costs
$O(\sum_{j\le J}(j^{-2}+j/n))=O(1)$.

Use $t_i=\overline{c_i}/c_i$ in the real case, $t_i=0$ in the complex case.
Define polynomials in two variables, writing $H_i$ for the product with
factor $i$ omitted:

$$
 H(z,w)=\prod_i(1+t_i z/\sqrt n+w/c_i),
 \qquad T(z,w)=\sum_i(x_i/c_i)H_i(z,w).
$$

Use the probability measure on $\mathbb C^2$ given by

$$
 d\mu_n=\frac{(n+1)(n+2)}{\pi^2 n^2}
 \left(1+\frac{|z|^2+|w|^2}{n}\right)^{-n-3}d^2z\,d^2w,
$$

where $d^2z$ is planar area. For $k=b+q\le n$, polar integration yields

$$
 \int |z|^{2b}|w|^{2q}d\mu_n=n^k b!q!\frac{(n-k)!}{n!}.
 \tag{3}
$$

For instance, insert $(1+y)^{-n-3}=\int_0^\infty s^{n+2}e^{-s(1+y)}ds/(n+2)!$
and integrate the two Gaussian moments. Distinct monomials are orthogonal.

**Transfer.** There is a Gram matrix of the claimed rank with

$$
 \frac{x^*Fx}{\operatorname{per} A\,\|x\|^2}
 \ge \frac{\int |T|^2d\mu_n}{L\int |H|^2d\mu_n}.
 \tag{4}
$$

For the real construction, use the $M$ unit vectors at angles
$\pi m/M$, $0\le m<M$, in the first two coordinates of $\mathbb R^3$
and the $S$ vectors

$$
 \left(\sqrt{2/n}\operatorname{Re} c_i,
 -\sqrt{2/n}\operatorname{Im} c_i,1\right).
$$

Change the Gaussian variables unitarily to
$u=(Z_1+\mathrm i Z_2)/\sqrt2$, $v=(Z_1-\mathrm i Z_2)/\sqrt2$, $h=Z_3$.
The product of the first $M$ forms is a nonzero constant times
$u^M+\theta v^M$, $|\theta|=1$, since the ratios of the $v$ and $u$
coefficients run over the $M$-th roots of unity. The other forms are
$(c_i u+\overline{c_i}v)/\sqrt n+h$. Divide $P,Q_3$ by the same
nonzero constant (the equatorial prefactor times $\prod_i c_i/\sqrt{n}$).
The branches coming from $u^M$ are respectively

$$
 P_+=u^n H(\sqrt n\,v/u,\sqrt n\,h/u),\qquad
 Q_+=\sqrt n\,u^{n-1}T(\sqrt n\,v/u,\sqrt n\,h/u).
$$

These expressions are polynomials after expansion. The other branch in
each case has equal norm, by interchanging $u,v$ and conjugating coefficients
before the common rescaling (the $x_i$ are real). It is orthogonal to the
first, since it has $v$-degree at least $M>S$. For the complex construction
use $M$ copies of the form $u$ and the forms $c_i u/\sqrt n+h$ in two
coordinates. This gives just the displayed branches with $Q_2$ in place of
$Q_3$ and no dependence on $v$. Both constructions have the asserted ranks
by inspection of their spans.

By (3), $\|P_+\|^2/n!=\int |H|^2d\mu_n$. In $\|Q_+\|^2/n!$ the
corresponding weight of each degree $k$ monomial of $T$ is the weight
in (3) times $n/(n-k)\ge1$. Keeping just this coordinate in (1)
proves (4).

## A uniform product estimate

Put $\rho=|w|$, $\lambda=|z|/\sqrt n$, $W=|z|^2+\rho^2$, and
$\eta=10^{-3}$. We claim that on $W\le\eta^2 n$, with
$s=\rho/(1-\lambda)$, one has

$$
 \max\bigl(|H|,\max_i |H_i|\bigr)
 \le C(1+\rho^2)\exp(s^2/2-30s-60s^4/n),
 \tag{5}
$$

with $C$ independent of $n,z,w$. All constants below may be large.

On circle $j$ the factors have the form
$1+(w/r_j)\xi^{-1}+a\xi^{-2}=(1-U\xi^{-1})(1-V\xi^{-1})$
where $a=z/\sqrt n$ or $0$. Thus $|UV|\le\lambda$ and
$|U+V|=\rho/r_j$. At most one root parameter can have modulus larger
than $1$; if $|U|>1$, for example, then

$$
 \rho/r_j\ge |U|-\lambda/|U|\ge(1-\lambda)|U|.
$$

Consequently $\max(1,|U|)\max(1,|V|)\le\max(1,s/r_j)$.
The circle product is $(1-U^{2j})(1-V^{2j})$. For $j\le4\rho$
its modulus is at most $4\max(1,s/r_j)^{2j}$. With a factor omitted
we may instead use $(2j)^2\max(1,s/r_j)^{2j}$ by the geometric sum
formula applied to each parameter. This costs $O(1+\rho^2)$ just once.
For $j>4\rho$, both parameters have modulus at most $1/2$ (otherwise
$\rho/r_j>1/2-2\lambda>1/4$). These circles together cost at most
$\prod_{j\ge2}(1+2^{-2j})^2<\infty$ and at most another factor $2$
for an omission, since the omitted factor has modulus at least $1-1/4-\lambda$.
Hence the left side of (5) is bounded by

$$
 C(1+\rho^2)\exp\left(6\rho+\sum_{j=2}^J 2j\log^+(s/r_j)\right),
$$

where $\log^+ y=\log\max(1,y)$. Extend the radii formula to all positive
integers and extend the sum accordingly, only increasing it. The sum
with radii $j$ in place of $r_j$ is at most

$$
 \int_0^s \frac{\lfloor t\rfloor(\lfloor t\rfloor+1)}{t}\,dt
 \le s^2/2+s .
$$

If $s\ge1000$, each integer $s/4\le j\le s/2$ satisfies
$100/j+10^4j^2/n<\log 2$ since $s\le2\eta\sqrt n$.
Thus for each such $j$ the actual summand is smaller by
$200+2\cdot10^4 j^3/n$. There are at least $s/5$ such integers;
this saves at least $40s+62s^4/n$. This proves (5), absorbing bounded
$s$ into the constant.

On this region the square of the exponential in (5) times the weight
$(1+W/n)^{-n-3}$ is at most $\exp(-60\rho-|z|^2/3)$. Indeed,

$$
 \begin{aligned}
 s^2 &\le \rho^2+3\lambda\rho^2
       \le \rho^2+\tfrac12|z|^2+\tfrac92\rho^4/n,\\
 -(n+3)\log(1+W/n)&\le -W+W^2/(2n)
 \le -W+\eta^2|z|^2+\rho^4/n .
 \end{aligned}
$$

In particular the bound is integrable even after multiplying by any
fixed polynomial in $|z|,\rho$.

## Cancellation and the tail

The error in replacing $T$ by $LH$ satisfies

$$
 \begin{aligned}
 |T-LH|
 &\le\sum_i |x_i/c_i|\,(\lambda+\rho/|c_i|)\,|H_i|\\
 &\le C(|z|+\rho)\max_i|H_i|.
 \end{aligned}
$$

Here $\sum_i|c_i|^{-2}=O(\log n)$, $\sum_i|c_i|^{-3}=O(1)$ and
$(\log n)/\sqrt n=O(1)$. By (5) and the ensuing integrability estimate,

$$
 \int_{W\le\eta^2n}|H|\,|T-LH|\,d\mu_n=O(1).
 \tag{6}
$$

Outside this region put $y=\sqrt{W/n}$. Each factor in $H$ is bounded
by $(1+y)^2\sqrt n/j$ on circle $j$ since $j\le\sqrt n$.
Using $\sum_{j=2}^J2j\log(\sqrt n/j)\le2J\sqrt n$ gives

$$
 |H|^2\le e^{4\delta n}2^{2S}(1+y^2)^{2S}.
$$

Since $S\le2\delta^2 n$ and
$(1-4\delta^2)\log(1+\eta^2)>4\delta+4\delta^2\log2$,
multiplication by the weight leaves at most
$e^{-cn}(1+y^2)^{-3}$ for some $c>0$. The integral of the latter
power over $\mathbb C^2$ is $O(n^2)$ by scaling. Thus the tail of
$\int |H|^2d\mu_n$ is exponentially small.

Finally $D=\int |H|^2d\mu_n\ge1$ by the constant term and (3).
Integrate $|T|^2\ge L^2|H|^2-2L|H|\,|T-LH|$ on the inner region
only. By (6), the tail estimate and (2),

$$
 \int |T|^2d\mu_n\ge L^2D-O(L).
$$

Substitution into (4) gives a ratio at least $L-O(1)$, as required.

## Lean proof

The Lean proof gives the following explicit version for $n\ge160000^2$:

$$
 \gamma\log n - (4\log 400 +120+288 e^{24})
 \le b_{\mathbb K}(n) \le \gamma\log n + 5\gamma,
 \qquad
 \gamma=\begin{cases}1/2&\mathbb K=\mathbb R,\\1&\mathbb K=\mathbb C.\end{cases}
$$

In [BapatSunderRatio.lean](../../lean/Conjectures/BapatSunderRatio.lean)
see `BapatSunder.eigen_two_fields`. The order is the natural number
parameter **plus one**, and the field flag is $1$ for real, $0$ for complex.
The supremum uses unit-diagonal Gram matrices in arbitrary finite dimension,
with a real Gram representation required in the real case.
The permanent sums over permutations, and row and column deletion use
the complement enumerations obtained by swapping the deleted index with
index zero and then omitting index zero. The definition of largest
eigenvalue uses the coordinate eigenvector equation and comparison with
every eigenvalue. The proof maximizes the Rayleigh quotient on the unit
sphere, varies a single coordinate to obtain the eigenvector equation,
and recovers a real eigenvector when needed. The rank assertions above
are not part of the formal statement.

### Upper bound by normal ordering

[BapatSunderFock.lean](../../lean/Conjectures/BapatSunderFock.lean)
works directly with the factorial inner product. Multiplication by
$X_i$ has adjoint $\partial_i$; expanding on one linear factor gives
the permanent recursion, hence (1). For the indicator bound let $f$ be
the product of the $d$ forms in the chosen set, $h$ the remaining product.
Write $M_g$ for multiplication by $g$. Define operators

$$
 A_0(f,g)=M_g M_f^*,\qquad
 A_{k+1}(f,g)=\frac{1}{k+1}\sum_i A_k(\partial_i f,\partial_i g).
$$

Then $M_f^*M_g=\sum_{k=0}^d A_k(f,g)$. Indeed, for $k\ge1$,

$$
 A_k(X_i f,g)=A_k(f,g)\partial_i+A_{k-1}(f,\partial_i g)
$$

by the product rule and induction on $k$; at zero keep just the first
term. Summing and inducting on $f$ now gives the identity by the product
rule. For $g=f$, all terms are positive semidefinite by construction.
Putting $a_k=\langle h,A_k(f,f)h\rangle$, the two sides of the
indicator estimate become

$$
 \sum_i \|(\partial_i f)h\|^2=\sum_{k=0}^d k a_k
 \le d\sum_{k=0}^d a_k=d\|fh\|^2 .
$$

Lean then uses a dual form of the nested-indicator argument. If $y_i$
are nonnegative on a finite set of size $m$ and the sum over every
$j$-element subset is at most $c\sqrt j-tj$, then

$$
 \sum_i y_i^2\le\sum_{j=1}^m (c(\sqrt j-\sqrt{j-1})-t)^2.
$$

Subtract the minimum $b$ and discard one new zero; the hypothesis
persists with $t+b$. In expanding the squares back, use the whole-set
bound on $2b\sum_i y_i$ and put back the missing nonnegative last
square. Apply this separately to both signs of each component of the
inner products of the marked vector $(Q_p)_p$ with the vectors obtained
from the individual coordinate tests. The subset bounds at $t=0$ follow
from the indicator estimate and Cauchy–Schwarz. This gives the same
factors $2d_n,4d_n$ as before, with $d_n\le5/4+(\log n)/4$.

### Discrete alternative to the integral estimates

[BapatSunderCircles.lean](../../lean/Conjectures/BapatSunderCircles.lean)
replaces the choice of radii, (2)'s logarithmic estimate and the analysis
after (4). Here are the conventions linking its chart bound to (4).
For $n\ge 160000^2$ let $N=\sqrt n$ and $J=\lfloor N/400\rfloor$.
Use $400\le j\le J$, with

$$
 m_j=2j-1,\qquad d_j=1/\sqrt j+\sqrt{j/N},\qquad
 R_j=jN/(N-j),\qquad B_j=(1-6d_j)/R_j .
$$

Since $d_j\le1/10$, place the points at $c=1/(B_j\xi)$ for all
$\xi^{m_j}=1$. There are $S=J^2-399^2<n/2$ points. Keep the same
test vectors and lifts. Take $(v,\gamma)=(1,1/2)$ over the reals and
$(0,1)$ over the complexes. Then the factor and the multiplier of its
omitted product are respectively

$$
 1+B_j\xi w+(v/N)\xi^2 z,\qquad
 x/c=\gamma B_j^2(1+v\xi^2).
$$

Thus these are exactly `factor` and `mark` in the file; the first variable
is $z$, the second $w$. Since $m_j>2$, the sum of $\xi^2$ vanishes,
and $\sum x/c=\sum |x|^2=\gamma\sum_j m_j B_j^2=L$. Joining two packets
multiplies their products, applies the product rule to their marked
sums and adds their gains. Hence `frame` gives $H,T,L$ from (4) with
these new circles. The transfer argument only requires $n-S>S$ and
the indicated forms and tests, not the old radii or even circle sizes.
By (3), `energy n` is exactly the squared norm used in (4), since
both degrees are at most $S$. The Lean inequality is

$$
 \frac{\mathrm{energy}_n(T)}{L\,\mathrm{energy}_n(H)}
 \ge \gamma\log n - (4\log 400 +120+288 e^{24}).
$$

Lean works in three coordinates $u,v',h$ (the unused coordinate $v'$
is zero in the complex vectors). Up to scaling, the forms on a circle are

$$
 \bar\xi u + v \xi v' + N B_j h,\qquad
 x=\gamma B_j(\bar\xi+v\xi).
$$

For equatorial points $\xi^M=1$ the forms are $a u + v\bar a v'$,
where $a=1-\bar\xi$ except at $\xi=1$, where $a=\mathrm i$.
Then $\bar a=-a\xi$, giving the product proportional to
$u^M-v(v')^M$. In real mode the coordinate swap followed by conjugation
fixes every vector and hence gives real Gram entries. It also exchanges
the two branches and preserves squared norms. The two supports are
disjoint since $M>S$. Homogenization with horizontal scale $N$ turns
the finite chart weights into the factorial weights in (1), with the
factor $n/(n-k)$ on the marked side. The proof keeps the $h$ coordinate,
then reindexes and normalizes to get a correlation matrix without
changing the quotient.

For the mechanism, majorize the square root of the weight of $z^a w^b$
by $W_k=\sqrt{n^k k!(n-k)!/n!}$, where $k=a+b$. The running degree
through block $j$ is at most $j^2$, so each additional degree on this
block costs at most $R_j$ by $W_{k+1}/W_k=\sqrt{n(k+1)/(n-k)}$.
Rotate all $\xi$ on the block by an auxiliary variable. Invariance
under rotation by an $m_j$-th root kills all angular degrees strictly
between $0$ and $m_j$. Price angular degrees at $t=1/d_j$; after
subtracting the angular constant we gain $t^{-m_j}$ by averaging.
For the product, the resulting coefficient budget is at most

$$
 \left(\frac{1+B_j R_j t+(v/N) R_j t^2}{t}\right)^{m_j}
 \le (1-d_j)^{m_j}\le 24/j^2 .
$$

For the marked sum the corresponding bound costs at most a factor
$m_j\gamma B_j^2(1+t^2)\le4$ more. On joining blocks the errors
$T-LH$ obey the product rule too. This yields a uniform weighted
coefficient bound for the full error, while $\sum_j d_j/j$ stays
bounded, so that the gain loses only a bounded amount.
