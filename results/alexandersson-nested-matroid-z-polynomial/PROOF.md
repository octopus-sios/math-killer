# Wide and thin regimes for Schubert matroid Z-polynomials

Let $\lambda_1\ge\cdots\ge\lambda_r>0$, $r\ge2$, and put $m=r-1$. Rows are counted from the top. These are sufficient conditions for $Z_{M_\lambda}$ to have $r$ simple negative roots:

* **Wide shapes:** $\lambda_r-1\ge 2m$ in every rank. For $r\le319$ it is enough that $\lambda_r-1\ge m$. There is no bound on the other parts.
* **Exceptional thin rows:** in every rank $r\ge3$ one may leave the bottom row completely unrestricted if $\lambda_{r-1}\ge9m$; in rank $r\ge4$ one may leave the bottom **two** rows unrestricted if $\lambda_{r-2}\ge27m$.
* **Thin shapes of bounded rank:** $\lambda_2\le3$ through rank 128, or $\lambda_2\le4$ through rank 64. This test also allows arbitrary nonnegative column activities in the rook model below.

For every fixed square-board width bound, even beyond the finite closure, $r-o(r)$ roots are simple and negative uniformly as $r$ grows (see the thin-regime theorem below).

In the first two assertions a common polynomial strictly interlaces all the indicated $Z$-polynomials:

$$
 D_m(t)=\sum_{j=0}^m\binom{m}{j}^2t^j.
$$

For a connected skew shape $\lambda/\mu$ the same interlacer works if consecutive rows overlap in at least $3m$ columns. The last (or first) overlap may be arbitrarily small if all the others are at least $9m$. For each common-interlacer result, nonzero finite nonnegative mixtures at fixed rank retain simple negative roots. The canonical upper bounds for straight-shape bases are $q_i=i+\lambda_{r+1-i}$.

The scale of the width condition for $D_m$ is necessary: even on rectangles there is an asymptotic interlacing transition at $(\sqrt2-1)/4$ times the rank, proved below. Moreover, an all-rank Jacobi interlacer with parameters depending only on the fixed minimum width would **have to be** the Narayana interlacer, not an interpolation with different parameters. Neither obstruction is a counterexample to real-rootedness.

This is a partial result on [Alexandersson's nested-matroid conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjNestedMatroidZ). The [author's research thread](https://github.com/PerAlexandersson/RealRooted/issues/2650) reports checks through rank 35, eventual real-rootedness along individual stretching rays, and several infinite families. The rank-uniform bounds, the specific Legendre interlacer and its limits here are different statements. [Xie–Zhang](https://arxiv.org/abs/2609.07636) covers sparse paving matroids, including uniform matroids, and proves interlacing in consecutive uniform ranks at fixed corank. [Eberhardt's counterexample](https://arxiv.org/abs/2609.20903) to real-rootedness for arbitrary matroids is not nested. The unrestricted nested conjecture remains open.

## 1. The expansion at returns to zero

We use as input [Alexandersson's Motzkin-path and rook-placement formula](https://www.symmetricfunctions.com/schubertMatroidZ.htm) (unpublished, with a proof sketch via the snake subdivision). Write $m=r-1$ and $B$ for the board of top-left corners of $2\times2$ squares. Row $i$ of $B$ consists of the integer columns $\mu_i<c<\lambda_{i+1}$; take $\mu=0$ for an ordinary Ferrers shape. Both the left and the right endpoints decrease weakly down the board. Let $R(E)$ count placements in rows from $E\subseteq[m]$, including the empty placement, with strictly decreasing columns as the occupied rows increase.

In the cited formula a path starts and ends at zero, never goes below zero and takes $r$ steps of size $+1,0,-1$. Its weight is $t^u(1+t)^{r-2u}$ times $R(E)$, where $u$ counts up-steps and $E$ comprises the internal times at which the height is positive. Summing gives $Z(t)$.

Set $x=(1+t)/(1-t)$, so $-1<x<1$ corresponds increasingly to $-\infty<t<0$. Dividing a path weight by $(1-t)^r$ gives a factor $x$ per level step and $(x^2-1)/4$ per up-down pair. Let $a_j(x)$ be the sum of these normalized weights for paths of length $j$ with no internal visit to zero, without rooks. For a composition $\ell_1+\cdots+\ell_b=r$ into positive parts, let $T$ be its set of proper partial sums. Cutting a path at **all** its internal visits to zero gives

$$
H(x):=\frac{Z(t)}{R([m])(1-t)^r}
=\sum_{\ell_1+\cdots+\ell_b=r}
p(T)\prod_{i=1}^b a_{\ell_i}(x),
\qquad p(T)=\frac{R([m]\setminus T)}{R([m])}.
$$

The sum includes every length $b\ge1$. The one-part term is exactly $a_r$. At the zeros of the ordinary Legendre polynomial $L_m$ normalized by $L_m(1)=1$, it suffices to bound the total contribution with sign opposite to $a_r$. Contributions with the same sign need not be small.

## 2. How much does forbidding a row cost?

Suppose every row of the board contains at least $W$ columns, with $W+1\ge m$. Then

$$
p(T)\le q^{|T|},\qquad q=\frac{m}{W+1}.
$$

To see this, fix $E$ of size $e$ and a row $i\in E$. From any placement in $E\setminus\{i\}$ of size $s$, select an unused column in row $i$ (at least $W-s$ choices). Add the row and column, then sort the chosen columns into decreasing order on the chosen rows. The result is legal: if two rows in increasing order have their columns in increasing order instead, exchanging the two columns stays inside both row intervals, by monotonicity of both endpoints. Sorting simply repeats such exchanges.

For any output using row $i$, the inserted column determines the input: remove that column and row $i$ and sort the rest. Thus the multiplicity is at most $s+1\le e$. Since $W-s\ge W-e+1$, at least $(W-e+1)R(E\setminus\{i\})/e$ placements use row $i$. Adding those that skip it gives $R(E)\ge (W+1)R(E\setminus\{i\})/e$. Delete the rows of $T$ one at a time. In this deletion step only the width of the row actually deleted is needed. Globally one can take $W=\min_i(\lambda_{i+1}-\mu_i-1)$ .

For a **straight** board there is a sharper comparison, writing $W=\lambda_r-1$ and $d=|T|$:

$$
 p(T)\le\frac{(m)^{\underline{d}}}{(m+W)^{\underline{d}}}
 \le\left(\frac{m}{m+W}\right)^d .
$$

Here $(k)^{\underline{d}}=k(k-1)\cdots(k-d+1)$. Slide the remaining rows in order to the first $m-d$ positions; the allowed widths can only increase. Fix all rooks in columns greater than $W$, and let $j$ be the last row used by them (zero if none). On $m-d$ rows the possible completions lie in a full rectangle of width $W$ and height $m-d-j$, hence number $\binom{W+m-d-j}{m-d-j}$ by Vandermonde. On all $m$ rows the same fixed rooks allow $\binom{W+m-j}{m-j}$ completions. The ratio is at most the displayed falling-factorial ratio, term by term. Any additional choices on all rows can only enlarge the denominator. This argument permits arbitrary nonnegative column weights **outside** the full $W$-column rectangle: the fixed weights cancel. In particular continuous deformation of those weights does not change the interlacer under the width condition.

## 3. Bounds on a single excursion

Use $x=\cos\theta$, $s=\sin\theta$ with $0<\theta<\pi$. We need three estimates:

$$
\begin{aligned}
\sum_{j\ge1}|a_j(x)|&\le 2,\\
|a_j(x)|&\le \frac{3\sqrt{s}}{4j^{3/2}}\quad(j\ge2),\\
|a_r(x)|&\ge\frac{\sqrt{s}}{2\sqrt{2}\,r^{3/2}}
   \quad\text{if }L_{r-1}(x)=0.
\end{aligned}
$$

**Generating function.** Write $A(z)=\sum_{j\ge1}a_j(x)z^j$. An excursion is either a single level step or an up-step and a down-step enclosing an arbitrary sequence of excursions. Thus $A=xz+(x^2-1)z^2/(4(1-A))$, or

$$
A(z)=\frac{1+xz-\sqrt{1-2xz+z^2}}{2}.
$$

The square root factors as $(1-e^{i\theta}z)^{1/2}(1-e^{-i\theta}z)^{1/2}$. Each factor has coefficient absolute sum 2: the nonconstant coefficients of $(1-z)^{1/2}$ are negative and their absolute values sum to 1 by the binomial series at $z\uparrow1$. The product has coefficient absolute sum at most 4 and begins $1-xz$. Since $a_1=x$, the first bound follows: $|x|+(4-1-|x|)/2\le2$.

Differentiate $A$ in $x$ and use the Legendre generating function $(1-2xz+z^2)^{-1/2}$. This gives $a_j'=L_{j-1}/2$ for $j\ge2$. As $a_j(1)=0$, the Legendre equation yields

$$
a_{k+1}(x)=\frac{(x^2-1)L_k^{\prime}(x)}{2k(k+1)},\qquad k\ge1.
$$

**Energy bounds.** Put $f(\theta)=\sqrt{s}\,L_k(\cos\theta)$ and $Q=(k+1/2)^2+1/(4s^2)$. Direct substitution in the Legendre equation gives $f''+Qf=0$. On $(0,\pi/2]$ the function $Q$ is decreasing. The two energies
$S=f^2+(f')^2/Q$ and $J=(f')^2+Qf^2$ satisfy $S'=-Q'(f')^2/Q^2\ge0$ and $J'=Q'f^2\le0$. Parity gives the same comparison with the center on the other half of the interval. In particular,

$$
S(\theta)\le S(\pi/2)\le\frac1{k+1},
\qquad J(\theta)\ge J(\pi/2)\ge\frac{k}{2}.
$$

Here are the constants in this step. For $v_h=4^{-h}\binom{2h}{h}$, one has $1/(4h+1)\le v_h^2\le1/(2h+1)$ by induction with $v_{h+1}/v_h=(2h+1)/(2h+2)$. For $k=2h$, the central absolute values of $(f,f')$ are $(v_h,0)$; for $k=2h+1$ they are $(0,kv_h)$. These follow from the Legendre generating function at $x=0$ and its derivative. Substitution, using $Q(\pi/2)=k(k+1)+1/2$, gives the displayed bounds.

By Cauchy–Schwarz and the definition of $S$,

$$
s^2|L_k^{\prime}(x)|=\sqrt{s}\,\left|f'-\tfrac12\cot\theta\, f\right|
\le\sqrt{s}\sqrt{S\bigl(Q+\tfrac14\cot^2\theta\bigr)}.
$$

If $ks\ge1$, then $Q+\cot^2\theta/4=k(k+1)+1/(2s^2)$, so the right side is at most $\sqrt{s}\sqrt{3k/2}$. For $k\ge2$ this gives the second bound since $\sqrt{3(k+1)/(2k)}/2\le3/4$. For $k=1$ use $a_2=-s^2/4$ directly.

For $ks<1$, use $|L_k^{\prime}|\le k(k+1)/2$. Indeed $|L_j|\le1$ on $[-1,1]$ by the [Laplace integral](https://dlmf.nist.gov/18.10#ii); telescoping $L_{j+1}^{\prime}-L_{j-1}^{\prime}=(2j+1)L_j$ gives the derivative bound. Hence $|a_{k+1}|\le s^2/4\le\sqrt{s}/(4k^{3/2})$, also sufficient since $(1+1/k)^{3/2}\le2^{3/2}<3$.

Finally at a zero of $L_k$ we have $f=0$ and $|f'|=\sqrt{J}\ge\sqrt{k/2}$. The formula for $a_{k+1}$ gives the third bound with $r=k+1$. We will also use $s\ge1/r$ at these nodes: since $|L_k(\pm1)|=1$, the derivative bound implies $1-|x|\ge 2/(k(k+1))$, and $s^2\ge1-|x|$.

## 4. Keeping only the errors with the wrong sign

We now prove the stronger assertion used in the theorem:

> At every zero of $L_{r-1}$, the sign of $H$ agrees strictly with that of $a_r$ if $p(T)\le (1/3)^{|T|}$, with $p(\varnothing)=1$ and $p(T)\ge0$.

This is a uniform statement about the composition sum, not a sampling assumption on shapes. The final inequalities in this section are certified with integer interval arithmetic.

Write $b(z)=1-\sqrt{1-z}=\sum_{j\ge1}\beta_j z^j$. Thus $\beta_j=v_{j-1}/(2j)$ in the notation of Section 3. Two useful sharp bounds are

$$
 |a_j|\le 2\beta_j,\quad |a_j|\le 2\sqrt{s}\,\beta_j\quad(j\ge2);
 \qquad |a_r|\ge (4/3)\sqrt{s}\,\beta_r\quad(L_{r-1}=0).
$$

The first follows coefficientwise from the two square-root factors, using $b^2=2b-z$; it holds for $j=1$ too. For the second put $k=j-1$. It suffices to bound $s^{3/2}|L_k^{\prime}|\le 2kv_k$. If $ks<1$, use the derivative bound of Section 3 and $v_k\ge1/(2\sqrt{k})$, since $\sqrt{k}v_k$ is increasing. Otherwise the squared left side is at most $S(\pi/2)(k(k+1)+k^2/2)$. For even $k\ge2$ use $S(\pi/2)=v_{k/2}^2\le2v_k^2$. For odd $k\ge5$ use $S(\pi/2)\le k v_{(k-1)/2}^2/(k+1)\le 2k^2 v_k^2/(k^2-1)$, again by monotonicity of $\sqrt{k}v_k$. Both give the stated bound; for $k=1,3$ substitution of $S(\pi/2)=2/5,9/50$ suffices. At an $L_k$ zero the central energy bound gives $|a_{k+1}|\ge v_{\lfloor k/2\rfloor}\sqrt{s}/(2(k+1))$. The ratio $v_{\lfloor k/2\rfloor}/v_k$ is at least $4/3$: for $k=2h$ the ratio increases from $4/3$ at $h=1$ (the consecutive quotient is $\frac{4(2h+1)^2}{(4h+1)(4h+3)}$), and an odd index only improves the bound.

Let $q=1/3$. Divide every term with a nonempty return set by $a_r$; **only a negative ratio can spoil its sign**. Bound the weight on those terms by $q^{|T|}$ and discard the favorable terms. At a node write $R_d=a_{r-d}/a_r$ and $\rho_{n,d}=\beta_{n-d}/\beta_n$. In what follows all generating functions use ordinary coefficients. Define

$$
 H^0_d=[z^d](1-2q b(z))^{-2},\qquad
 h_d=[z^d](1-q\widehat A(z))^{-2},\qquad
 \widehat A(z)=\sum_{j\ge1}|a_j|z^j.
$$

Mark the unique large part $r-d$ when $d\le D<r/2$. Its two sides are arbitrary sequences; this explains the **square** in the denominator. Let $h_d^+,h_d^-$ denote the portions of $h_d$ from products of positive or negative sign, respectively. The exact negative charge for these terms is $(R_d)^{+}h_d^-+(-R_d)^{+}h_d^+$. Choose $J\le D$. Keep this expression for $d\le J$ (including $d=0$, charge zero). In the rest use the absolute majorant: mark one longest part, use $2\sqrt{s}\beta_j$ there and $2\beta_j$ on the others. After division by $|a_r|$ this costs at most $3/2$ times the coefficient computed with the $\beta_j$'s and the factor $(2q)^{b-1}$ for $b$ parts, divided by $\beta_r$. Only the all-singleton word lacks a part of length at least two; its true normalized cost is at most $3r^2 q^{r-1}$ by Section 3.

The normalized total of the catalytic majorant just used is

$$
 P_n=\sum_{b=1}^n b(2q)^{b-1}\prod_{i=1}^{b-1}\frac{2(n-i)}{2n-i-1}.
$$

Indeed $[z^n]b(z)^b/\beta_n$ is $b$ times this product without the power of $2q$, by Lagrange inversion in $b=z/(2-b)$. Subtract the majorant for **all** words with large part $r-d$, $0\le d\le D$. Add back the actual marked charges for $1\le d\le J$, and for $J<d\le D$ add back their bound $\tfrac32\rho_{r,d}h_d$. Equivalently, subtract the nonnegative deficits $H^0_d-h_d$ in that last range. The products in $P_n$ increase with $n$, while $\rho_{n,d}$ decreases. Hence for a whole range $u\le r\le v$ the total negative charge is bounded by

$$
\begin{aligned}
 &3u^2 q^{u-1}
 +\tfrac32\left(P_v-\sum_{d=0}^D \rho_{v,d} H^0_d
                   +\sum_{d=J+1}^D \rho_{v,d}h_d\right)\\
 &\qquad+\sum_{d=1}^J \big((R_d)^{+} h_d^-+(-R_d)^{+}h_d^+\big).
\end{aligned}
$$

Here $u\ge320$; at $v=\infty$ the conventions are $P_\infty=(1-2q)^{-2}=9$ and $\rho_{\infty,d}=1$. It is the **nonnegativity of the subtracted deficits**, not monotonicity of the polynomial being tested, that permits this substitution.

**Backward Chebyshev estimate.** Let $T_j,U_j$ be the ordinary first- and second-kind Chebyshev polynomials. The Legendre derivative recurrence gives $(n+1)a_{n+1}=(2n-1)x a_n-(n-2)a_{n-1}$. At the node $R_0=1,\ R_1=rx/(r-2)$, using $L_{r-2}^{\prime}=xL_{r-1}^{\prime}-(r-1)L_{r-1}$. Thus
$R_{i+1}=2xR_i-R_{i-1}+k_i(xR_i-R_{i-1})$, $k_i=3/(r-i-2)$. With $C_i=R_i-e^{-i\theta}R_{i-1}$ the extra term is $k_i\Re(e^{i\theta}C_i)$ and $|C_i|\le(s+2/(r-2))\prod_{h<i,\ h\ge1}(1+k_h)$. Solve the inhomogeneous Chebyshev recurrence by superposition: the initial error $2x/(r-2)$ gets the multiplier $U_{d-1}$ and forcing at step $i$ gets $U_{d-i-1}$. Since $|U_{l-1}|\le\min(l,1/s)$, summing the telescoping products yields

$$
 |R_d-T_d(x)|\le
 \left(1+\frac{2d}{u-2}\right)
 \prod_{i=1}^{d-1}\left(1+\frac3{u-i-2}\right)-1 .
$$

Intersect this interval with $|R_d|\le3\rho_{u,d}/2$. These two bounds avoid a root isolation in every rank up to infinity.

**Finite rational comparisons.** The function `split_certificate` in `verify.py` certifies the displayed negative-charge bound on $[0,1]$; parity covers negative nodes. It uses $J=150$, $D=\min(6000,\lfloor(u-1)/2\rfloor)$, the consecutive ranges starting at $u=320$, ending at $v=\min(12003,\lfloor26u/25\rfloor)$ and restarting at $v+1$, then $[12004,\infty)$. Here are details for replay or an independent implementation:

* On 4096 equal intervals take $a_i$ at the midpoint plus/minus its derivative bound times the half-width. For $i=1$ the derivative is 1, and for $i\ge2$ it is at most $\min(1,1/\sqrt{i s})/2$ in absolute value by the energy bound for $L_{i-1}$ in Section 3. For $T_d$ use $\min(d^2,d/s)$. Use the smallest $s$ on the interval. Interval upper bounds on both signs of each $a_i$ feed two nonnegative convolutions, adding parities modulo two. They compute upper bounds for $h_d^\pm$. In a nodal ratio interval $[l,h]$, take the maximum of $(h)^{+}h_d^-$ and $(-l)^{+}h_d^+$.
* For the unsigned sum use 512 equal intervals and a sequence $e_i\ge |a_i|$ using the midpoint bound through $i=700$ and $2\beta_i$ thereafter. Up through $M=2400$ these bounds are rounded upwards to multiples of $1/S_0$, $S_0=2^{27}$; beyond $M$ use $2\beta_i$ exactly. The tail sum is $2v_M$. Form $f=(1-q e)^{-1}$, $h=f^2$ by $f=1+qef$ and $h=f+qeh$. Rounded down through $M$, the lost total in $h$ is at most $20M/S_0$: each recurrence loses at most $M/S_0$ locally and its resolvent has coefficient sum $(1-q\|e\|_1)^{-1}<4$. If $D>M$, subtract the computed lower prefix sum from the total coefficient sum of the squared resolvent, then multiply by the endpoint ratio for degree $D$ in the displayed bound. Although an outward-rounded envelope can exceed $2\beta_i$, the monotonicity argument above used the **true** $h_d\le H^0_d$ before this replacement.
* Legendre midpoint values use the three-term recurrence at scale $2^{70}$. Its local rounding error is at most $3/2^{70}$. The complex transfer $y_j-e^{-i\theta} y_{j-1}$ rotates and then multiplies its real part by $\frac{j}{j+1}$, a contraction. Thus the accumulated value error in $L_j$ is at most $3j(j+1)/(2\cdot 2^{70})$, and in $a_j=(x L_{j-1}-L_{j-2})/(2j)$ at most $4(j+1)/2^{70}$ including rounding. The analogous Chebyshev rotation gives value error at most $d^2/2^{70}$. The $\rho$ ratios use outward integer rounding; $P_v$ is rounded up after 100 terms (the geometric tail adds less than $1/S_0$). Only the vectorized convolutions and sums use bounded integers. For example their nonnegative input norms are at most $2.01$ on the scale $S_0$, so the fine positive/negative resolvents, including rounding, have total norms less than 4 and 11 for $f$ and $h$. Each dot product fits signed 64 bits; $2.01\cdot 11 S_0^2<2^{63}$. Bounds on the separate input norms are checked before the recursions.

For $2\le r\le319$, `small_ranks` brackets every positive $L_{r-1}$ root (signed opposite endpoint evaluations with the error bound above; the known zero at 0 and reflection account for the rest). Integer Newton iterates only **suggest** the centers. The intervals have radius $2^{-40}$. At each root compute the opposite-sign mass of $A/(1-q'A)$ by the same two nonnegative recursions; the one-part term has the correct sign. For the stronger small-rank straight bound $W\ge m$ use $p_d\le\tfrac12((m-1)/(2m-1))^{d-1}$ for $d\ge1$. Taking $q'=\max(1/3,(m-1)/(2m-1))$ and multiplying the error by $1/(2q')$ also covers all inputs with $p_d\le (1/3)^d$. The checked input norm here is below $1.9$, so the positive/negative renewal has total norm less than 39, including rounding, and again $1.9\cdot39 S_0^2<2^{63}$.

In both ranges the certified negative charge is strictly below 1. At all nodes $H$ therefore has the sign of $a_r$, which is opposite to $L_{r-1}^{\prime}$. At $x=\pm1$ the only surviving word consists of singletons, with $H(1)=1/R([m])$ and $H(-1)=(-1)^r/R([m])$. The $r$ intervals formed by the nodes and endpoints all have a sign change, so each contains exactly one simple root. The substitution preserves order and gives negative $t$; Rodrigues' formula gives $(1-t)^m L_m((1+t)/(1-t))=D_m(t)$. All the signs are independent of the board, so the conclusion persists for nonzero finite nonnegative mixtures of the same rank.

### All ranks with genuinely thin terminal rows

The sign certificate bounds only the **sum of the negative terms**. This allows exceptions in the width condition. If the last cut is exceptional, require all other adjacent-row overlaps to be at least $9m$. By the one-row insertion argument, a return set with $g$ nonexceptional cuts has weight at most $9^{-g}$ (delete just those cuts). If $g\ge1$ and there is at most one exceptional return, this is at most $3^{-|T|}$. The only uncontrolled nonempty set is $\{m\}$, whose relative contribution is nonnegative since $xR_1=rx^2/(r-2)$. Thus for $r\ge3$ the last overlap can be **arbitrarily small**. Reflection gives the same assertion at the first cut. In rank two the sole node is zero and a return there has zero weight.

For a straight board the last **two** overlaps can be arbitrarily small if all others are at least $27m$. For $g\ge1$ the same comparison is $27^{-g}\le3^{-|T|}$. It remains to group the purely exceptional terms; this time they need not be harmless individually. Write $p_1,p_2,p_{12}$ for the avoidance probabilities of the last row, the penultimate row, or both. Then $p_1\ge p_2\ge p_{12}$: moving the retained last row up to the penultimate row only increases its allowed width. Put $y=x^2$. Their grouped contribution divided by $a_r$ is

$$
 p_1 xR_1 + (p_2 a_2+p_{12}y)R_2,\qquad
 xR_1=\frac{ry}{r-2},\quad
 R_2=\frac{r}{r-3}\left(\frac{(2r-3)y}{r-2}-1\right),\quad a_2=-\frac{1-y}{4}.
$$

For $r\ge5$ and $R_2\ge0$, $R_2\le (2r-3)xR_1/(r-3)\le4xR_1$, so the sum is nonnegative. For $R_2<0$ and $y\le1/5$, use $p_2a_2+p_{12}y\le0$. For $R_2<0$ and $y>1/5$, discard $p_2 a_2 R_2\ge0$ and use $p_1\ge p_{12}$ and $xR_1+yR_2=ry((2r-3)y-1)/((r-2)(r-3))\ge0$. The same check works at $r=4$: the only nodes have $y=0,3/5$ and at the latter $R_2=2\le4xR_1$. At rank three the primitive is $a_3=x a_2$, and at the two nodes $H/a_3=1+p_1+p_2-2p_{12}\ge1$. In particular the all-rank assertion reaches nonrectangular shapes with shortest row 1; this extension is not a statement just about long stretches of a fixed shape.

## Finite closure on thin boards

This test does not assume that any row is wide. A prescribed list of columns, read right to left, can be placed in increasing rows $i_1<\cdots<i_k$ subject to the deadlines $i_j\le h_j$ (the heights of those columns). Its coefficient in the multiaffine column-weight formula is the sum over these row choices of path weights with all these cuts positive. With $B_j=[z^j]\,(1-A)^{-1}$ and $B_0=1$, inclusion–exclusion expresses the summand as

$$
 K_{r,I}(x)=\sum_{U\subseteq I}(-1)^{|U|}\prod_{\ell\ \mathrm{between\ cuts\ of}\ U} B_\ell(x),
$$

where the two ends are cuts too. For $i<j$ this is $B_r-B_i B_{r-i}-B_j B_{r-j}+B_i B_{j-i} B_{r-j}$. Thus two cumulative sums over an upper triangular array test **every pair of deadlines**, not just rectangular boards. For a third cut $k$ use $K_{r,I\cup\{k\}}=K_{r,I}-K_{k,I}B_{r-k}$ for $I$ below $k$, and accumulate in the third deadline.

For each tested rank, `thin_ranks` constructs ordered rational test points near the zeros of $L_r^{\prime}$ (proximity is not needed for the conclusion). The degree $r$ and parity are known, so the alternating signs on these points, their reflections and the two endpoints certify $r$ distinct zeros. At the internal points every feasible list sum has the same strict sign, including the empty list; at the two endpoints only the empty placement contributes. Nonnegative column activities therefore preserve the conclusion. The fixed-point $B_j$ recurrence uses $(j+3)B_{j+1}=(2j+3)xB_j-jB_{j-1}$. Its complex transfer contracts just as in the Legendre recurrence; its real-part multiplier is $\frac{j}{j+3}$. Thus the value error after conversion to scale $S_0$ is below two units. Product error bounds are subtracted *before* cumulative summation. This is a finite closure in rank and square-board width, not an exhaustive claim for all thin shapes of those ranks.

## All fixed widths: most zeros in the thin regime

For each fixed integer $k$, **uniformly over straight boards with at most $k$ square columns**, $r-o(r)$ zeros are simple and negative as $r\to\infty$. In the angular variable $x=\cos\theta$ the number of distinct real roots in any subinterval of $(0,\pi)$ divided by $r$ tends to its length divided by $\pi$. This is a density statement, not full real-rootedness at fixed width.

To prove uniformity, take any sequence of such boards with ranks tending to infinity. Pass to a subsequence with the same number of columns, and, in order of increasing height, each height either fixed or tending to infinity. Give the placements equal probability. For a placement with occupied row set $I$, its normalized path polynomial is $K_{r,I}$ from the preceding inclusion–exclusion formula, and $H$ is the mean of these polynomials. Separate the rooks in fixed-height columns (rows bounded by a constant $L$) from those in growing columns.

For every fixed $M>L$, the probability of a growing-column rook within $M$ rows of either end tends to zero. Indeed, condition on the selected columns and the fixed-height rooks; the growing-column rows are a uniformly chosen increasing list above the last fixed row and below their respective increasing deadlines. Write $h$ for the minimum growing height. Replace an offending row by any unused slot between $M+1$ and $\min(h,r-1-M)$ and sort. This remains legal: rows at most $h$ meet every growing deadline, and unchanged rows above $h$ can only move to later positions in the list. There are arbitrarily many replacement slots and at most $2Mk$ preimages per output (specify the deleted end row and the replacement's position). This argument is uniform in the conditioning. The distribution of the bounded rooks' row set has, on a further subsequence, a limit $\nu$ on subsets of $[L]$, with $\nu(\varnothing)>0$: simply erase the bounded rooks, an operation of multiplicity at most $(1+L)^k$.

On a compact bulk interval $\delta\le\theta\le\pi-\delta$, $|B_j|\le C_\delta(j+1)^{-3/2}$ by the Jacobi formula for $B_j$ and Darboux asymptotics. In each inclusion–exclusion product there are at most $k+1$ gaps, hence one has length at least $r/(k+1)$. If a growing rook is a prescribed return and is farther than $M$ from both ends, another gap has length at least $M/(k+1)$: use the side of that return not containing the longest gap. Such products are $O_{\delta,k}(r^{-3/2}M^{-3/2})$. On the exceptional placements of probability tending to zero use just the longest-gap bound. First sending $r$ and then $M$ to infinity shows that erasing all growing rooks changes the mean by $o(r^{-3/2})$, uniformly on that bulk interval.

For the bounded rooks, a nonempty return subset $T$ has all initial gaps of fixed length and last gap $r-d$ with $d=\max T$ (take $d=0$ for $T=\varnothing$). Darboux's formula now writes $r^{3/2}H(\cos\theta)$, up to a uniform $o(1)$, as

$$
 C(\theta)\Re\left(e^{i((r+3/2)\theta-3\pi/4)}\,\Phi(\theta)\right),
 \qquad C(\theta)>0 .
$$

Here $\Phi$ is the $\nu$-average of the sum over $T$ of $(-1)^{|T|}e^{-id\theta}$ times the product of $B_j(\cos\theta)$ over the initial gaps. It is a trigonometric polynomial and $\Phi(0)=\nu(\varnothing)>0$, since all $B_j(1)=1$. Outside arbitrarily short neighborhoods of its finitely many zeros and of the endpoints, its phase has bounded derivative and its modulus is bounded below. Consecutive integer multiples of $\pi$ of the total phase give alternating signs. Thus the liminf of the normalized root count in each interval is at least its normalized length. Applying this also to the complementary intervals and using the degree bound gives convergence. The same lower bound on the full interval gives $r-o(r)$ distinct roots; at most $o(r)$ of them can use extra multiplicity. Every sequence had such a subsequence, which proves the uniform assertion.

## The linear-width obstruction is real

Here is a sharp asymptotic boundary for the **interlacer**, not for real-rootedness. Take a rectangular square-board with $m=r-1$ rows of width $W$, corresponding to a uniform matroid. Suppose $r\to\infty$ and $W/m\to c\ge0$ is finite. For $c>(\sqrt{2}-1)/4$, $D_m$ strictly interlaces for all sufficiently large $r$; for $c<(\sqrt{2}-1)/4$, it fails to interlace for all sufficiently large $r$. We make no assertion at equality. In particular no fixed minimum width can suffice for the Legendre interlacer.

Indeed $p(T)=p_d=(m)^{\underline{d}}/(m+W)^{\underline{d}}$ for $d=|T|$, by counting rectangular placements. Hence $H(x)=[z^r]F_r(A(z))$ with $F_r(w)=\sum_{b=1}^r p_{b-1}w^b$. On compact subsets of $|w|<1$ these polynomials and their derivatives converge to those of $F(w)=w/(1-qw)$, $q=1/(1+c)$, by termwise domination.

We give the coefficient estimate since signs in the middle of the spectrum matter here. On any compact subinterval of $0<\theta<\pi$ the two branch points $z_\pm=e^{\pm i\theta}$ of $A$ stay separated, and $|A(z)|$ is uniformly less than one on the closed disk. To see the latter, the unrestricted excursion series is

$$
\frac{1}{1-A(z)}=
\int_{-1}^1\frac{2\sqrt{1-y^2}}{\pi}\,
\frac{dy}{1-z(x+i s y)},\qquad x=\cos\theta,\ s=\sin\theta .
$$

This follows by expanding the integral: its even semicircle moments are $\binom{2j}{j}/(4^j(j+1))$ and its odd ones vanish, which counts the up-down pairs of the path. For $|z|\le1$ the real part of this integral is strictly greater than $1/2$, since $|x+i s y|<1$ off the endpoints. The radial limits at the two branch points exist by integrable endpoint domination. The strict disk bound now follows from the displayed identity and continuity.

Near $z_+$ the coefficient of $(1-z/z_+)^{1/2}$ in $A$ is $-\sqrt{1-e^{2i\theta}}/2$ (the branch from the unit disk), with its conjugate at $z_-$. In $F_r(A)$ the two coefficients acquire factors $F_r'(A(z_\pm))$. Subtract these two square-root terms. The remainder on the unit circle has integrable second angular derivative, uniformly in $r,\theta$ on the stated compact range: locally its expansion has an analytic part and a remainder starting at order $3/2$ with analytic coefficients and uniformly bounded derivatives, by the disk bound and the expansion in powers of the square root. Away from the branch points the derivatives are uniformly bounded. Two integrations by parts thus bound its coefficient by $O(r^{-2})$. In particular, writing $\omega_r=\sqrt{1-e^{2i\theta}}e^{-ir\theta}$ and $\beta_r=-[z^r]\,(1-z)^{1/2}$,

$$
H/\beta_r=\Re\!\left(\omega_r F_r'(A(z_+))\right)+o(1),
\qquad a_r/\beta_r=\Re\omega_r+o(1).
$$

Here $\beta_r$ is of order $r^{-3/2}$ by the central binomial bounds. At a Legendre node $a_{r-1}/a_r=rx/(r-2)$, from the Legendre derivative recurrence. Applying the same coefficient estimate at degree $r-1$ to $A$, with $\beta_{r-1}/\beta_r\to1$, shows $\Im\omega_r=o(1)$ there, since $s$ is bounded below. Also $|a_r|/\beta_r$ is bounded away from zero by the nodal lower bound. Therefore along nodes with $\theta\to\theta_0\in(0,\pi)$,

$$
\frac{H}{a_r}\longrightarrow
\Re\left(1-\frac q4(3+e^{2i\theta_0})\right)^{-2}.
$$

For $4/q-3>\sqrt2$ this limit is positive: the real part of the quantity being inverted exceeds the absolute value of its imaginary part. For $4/q-3<\sqrt2$ the limit is negative at $\theta_0=\pi/8$; Legendre nodes approach this angle, for instance by Sturm comparison in the equation for $f$ above. The wrong sign there rules out interlacing.

For completeness, in the positive regime nodes approaching the endpoints cause no exception. By symmetry take $\theta\to0$. For fixed $b$, the $b$-part sum divided by $a_r$ tends to $b$: the terms with all but one part equal to 1 have $a_{r-b+1}/a_r\to1$ by the backward Chebyshev estimate above. For terms with two or more parts of length at least 2, mark a longest part (at least $r/b$, costing at most $(3/\sqrt2)b^{3/2}|a_r|$ by Section 3); another part then costs at most $\sum_{j\ge2}|a_j|=O(\sqrt{s})$. Marking that part in at most $b$ ways bounds the absolute sum divided by $|a_r|$ for $b<r$ by a constant times $b^{5/2}(\sum |a_j|)^{b-1}$. Now $\sum |a_j|\to1$ and $p_{b-1}\le(m/(m+W))^{b-1}$. Since $q<1$, dominated summation gives $H/a_r\to(1-q)^{-2}$ (the all-singleton term is exponentially small). Compactness of the possible node angles proves the eventual sign result at every node.

### What a width-dependent Jacobi interlacer would have to be

Fix any integer $W\ge0$. Suppose fixed $\alpha,\beta>-1$ give a common interlacer $P_{r-1}^{(\alpha,\beta)}(x)$ in the transformed coordinate for **all** straight boards of minimum square-row width $W$ in all sufficiently large ranks. Then necessarily $\alpha=\beta=1$. This is a necessary condition, not a proof of the Narayana interlacer conjecture.

Use two boards. First, on the $W$-rectangle the coefficient estimate just proved with $q=1$ agrees up to $o(\beta_r)$ in the bulk with the unrestricted moment $B_r=[z^r]\,(1-A)^{-1}=P_r^{(1,1)}(x)/(r+1)$. This is because the limiting derivative is the same as for $A/(1-A)$, also when $W=0$. Second, take the first $r-2$ square-row widths equal to $L$ and the last equal to $W$. At fixed $r$, as $L\to\infty$ the normalized polynomial tends to $a_r+x a_{r-1}/(W+1)$. Indeed the placements with $r-2$ distinct columns greater than $W$ contribute the leading term in $L$: all first $r-2$ rows are occupied, and there are $W+1$ choices in the last row, one of which permits a return. The limiting signs must therefore be weakly correct if the interlacer works for every finite board.

To spell out the sign test, put $h=(\alpha+\beta)/2$. At an interior Jacobi node the Darboux phase of the interlacer is $\phi=(r+h-1/2)\theta-(\alpha+1/2)\pi/2$. By [the Jacobi asymptotic formula](https://dlmf.nist.gov/18.15.E4_5), $\cos\phi=o(1)$; the sign of the derivative in $x$ is that of $\sin\phi$, by the derivative formula with parameters increased by one. Such nodes tend to any prescribed bulk angle by the same asymptotic. The required sign is opposite to that derivative. The first board has the phase of $B_r$, whose phase minus $\phi$ is $\delta_B=(2-h)\theta+(\alpha-1)\pi/2$. The second uses $a_r=(x^2-1)P_{r-2}^{(1,1)}(x)/(4(r-1))$, with **negative** prefactor; its Jacobi phase minus $\phi$ is $\delta_A=-h\theta+(\alpha-1)\pi/2$. The phase of $a_{r-1}$ is one $\theta$ smaller and its leading amplitude is asymptotically the same. The Darboux amplitudes after normalization are of order $\beta_r$ and positive apart from the specified sign. Thus the two necessary conditions at every $0<\theta<\pi$ are

$$
\sin\delta_B\ge0,\qquad
\sin\delta_A+\frac{\cos\theta}{W+1}\sin(\delta_A-\theta)\le0.
$$

At $\theta\downarrow0$ the two force $\sin((\alpha-1)\pi/2)=0$, so $\alpha=1+2k$ for an integer $k\ge0$. By parity of the transformed matroid polynomial and Jacobi reflection, $\beta=1+2l$ with $l\ge0$ as well. If $k+l>0$, then $h=1+k+l\ge2$. The phase $\delta_A=k\pi-h\theta$ sweeps an interval of length at least $2\pi$ starting at an integer multiple of $\pi$; at an interior point with $\sin\delta_A=1$ the second condition would require $1+\cos^2\theta/(W+1)\le0$. This proves the necessity. Parameters depending on rank or on more than the minimum width are not excluded.

## Source of the path model

For clarity, one can recover the unweighted input in Section 1 from the snake subdivision as follows. The internal-face bijection in [Aydin et al., §4.1, (3)](https://arxiv.org/abs/2611.32845) indexes faces by a connected snake and a subset of its low valleys. Each chosen valley adds a component. By [valuativity of the Z-polynomial](https://doi.org/10.1112/jlms.12984) and multiplicativity under direct sums, the face contributes the product of the component polynomials with one minus sign per chosen valley.

In north/east step notation, the two paths of a connected snake are $NpE$ and $EpN$ for one word $p$. Write $d_j$ for the number of east steps before north step $j$ of $p$, and $d_0=0$. The east offsets of the north steps of the upper snake path are $0,d_1,\ldots,d_{r-1}$ and those of the lower path are $1+d_1,\ldots,1+d_{r-1},\lambda_1$. Comparing with the containing shape, the weakly decreasing sequence $\eta_i=d_{r-i}$ satisfies $\mu_i\le\eta_i<\lambda_{i+1}$ for $1\le i<r$, with $\eta_r=0$. Conversely these constraints specify exactly the possible words $p$.

There is a valley just before north step $j$ of $p$ if $d_j>d_{j-1}$. It is low precisely if this north step of the upper snake path can move one position earlier within the parent shape, i.e. $d_j>\mu_{r-j}$. Thus the low valleys correspond to the corners $(i,\eta_i)$ with $\eta_i>\max(\eta_{i+1},\mu_i)$. They give a placement on $B$, and this is bijective: scanning from bottom to top, at an unoccupied row set $\eta_i=\max(\eta_{i+1},\mu_i)$, and at an occupied row set it to the chosen column. Flipping the lower path at the valley indexed by $j$ makes the two paths meet at rank $j$.

A connected snake of rank $a$ has the Narayana polynomial of degree $a$ for its $Z$, by the [ribbon theorem and deletion proof](https://github.com/ProgramComputer/open-math-research/blob/d27bf1897bff2f426d57bea5efdbc9fca6f17d4f/topics/ribbon-matroids/proof.md). This is the unrestricted marked Motzkin enumerator of length $a$: its gamma coefficient at $k$ is the number $\binom{a}{2k}\binom{2k}{k}/(k+1)$ of ways to insert a Dyck path of semilength $k$ among the level steps. The product for a set of chosen valleys therefore counts paths returning to zero at all the corresponding ranks. Inclusion–exclusion over that set leaves paths *positive* at every low valley of the snake. Reversing the path and exchanging up and down steps preserves its weight and turns a cut $j$ into $i=r-j$. Summing over snakes gives exactly the rook restriction in Section 1.

## Verification and scope

Run `python3 -I verify.py` (integer arithmetic, including NumPy integer arrays). Besides the certificates, it compares a path transfer with an independent flat-lattice recursion on small straight and skew shapes. At rank 64 the uniform square widths 5 and 7 give, respectively, failure and success of the Legendre interlacer by exact signed remainders. Neither is a failure of real-rootedness. No Lean formalization is claimed.
