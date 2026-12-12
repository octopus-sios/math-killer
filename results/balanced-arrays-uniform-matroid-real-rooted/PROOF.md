# Strict interlacing for every four-column balanced array

Fix a column count $d\ge2$ and a row cap $1\le r\le d$. Let $a_{h,k}$ count labeled binary arrays with $h$ rows, $d$ columns, exactly $k$ ones per column and at most $r$ ones per row. Put $P_h(q)=\sum_k a_{h,k}q^k$, $D_h=\lfloor hr/d\rfloor$ and $N=n+1$.

**Main theorem (full four-column slice).** For every $2\le d\le4$, every $1\le r\le d$ and every $n\ge0$, the simple negative zeros of the consecutive rows $P_n$ and $P_N$ strictly alternate. In increasing modulus the new row starts. The previously open case of this assertion is $U_{2,4}$. Its single-row real-rootedness was already known. The [four-column proof](#full-interlacing-in-four-columns) compares the two rows at the original unit weights; it does not claim a result for all five-column arrays.

**Theorem (first two roots, all heights and caps).** In each of $P_n,P_N$, the two zeros of smallest modulus are simple and negative, using all available zeros if the degree is below two. Every other zero has strictly larger modulus. Writing $\alpha_j$ and $\beta_j$ for the moduli from the old and new rows respectively, these initial lists strictly alternate:

$$
\beta_1<\alpha_1<\beta_2<\alpha_2
$$

with nonexistent entries omitted. In particular this holds for the original four-column, cap-two polynomial at every height, not merely eventually. Sections 1–4 handle the two-root assertion for $d\ge13$ as part of a growing-prefix result. Section 5 closes the remaining widths.

**Theorem (full interlacing in two sectors).** The polynomials $P_n,P_N$ have only simple negative zeros, and these zeros strictly alternate, if either of the following holds:

1. $2d\ge n+2$;
2. $d<N$ and $d^2\ge Nr\log(8N/d)$.

The logs are natural. In order of **increasing modulus**, the order is $\beta_1<\alpha_1<\beta_2<\alpha_2<\cdots$, omitting nonexistent terms. This includes degree increases and ties in degree. For example, the second range contains $r=2$, $n=t^3$, $d=t^2$ for all sufficiently large integers $t$; both degrees are $2t$ and $d/n\to0$.

**Theorem (nearest zeros at every height).** Let $m\ge1$ satisfy

$$
(1+1/m)^d\ \ge\ 64(m+1).
$$

For each $h=n,N$, the $\min(m,D_h)$ zeros of $P_h$ nearest the origin are simple and negative, and every other complex zero has strictly greater modulus. These two initial lists strictly alternate in the same order as above. There is **no** restriction on the height or cap. For instance, this gives interlacing of the first two available roots for all $d\ge13$ and all heights. More generally $d\ge(m+1)\log(64(m+1))$ suffices. In particular the number controlled, up to the degree, grows at least on the order of $d/\log d$.

These are partial results on [Alexandersson's conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) and its [consecutive-row question](https://github.com/PerAlexandersson/RealRooted/issues/2005), not a proof of unrestricted real-rootedness. What distinguishes the assertions from single-row real-rootedness is the ordering of the two sets of roots. [ProgramComputer's prior results](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/README.md) include all-height real-rootedness for $(r,d)=(2,4)$, all-height interlacing at corank one, interlacing of the nearest root at all caps, eventual interlacing for fixed proper rank and dimension, and an ineffective uniform eventual real-rootedness theorem. The final section proves that stronger four-column conclusion. At rank one the stronger window of $d+1$ interlacing rows is already [Ding's Theorem 1.3](https://doi.org/10.1016/j.disc.2025.114522); at full rank real-rootedness of the binomial powers follows by Schur–Szegő composition.

## 1. A sharp two-height coefficient comparison

All quotas from zero to $D_h$ occur: give the columns successive blocks of length $k$ from the cyclic list of row labels. No column repeats a label and each row is used at most $\lceil dk/h\rceil$ times. Larger quotas exceed total capacity. At $h=0$ the polynomial is $1$. In particular $D_N-D_n\in\{0,1\}$. Write $R_{h,k}=a_{h,k}/a_{h,k-1}$ on its positive support. Our key inequalities, whenever both displayed ratios exist, are

$$
\frac{R_{N,k}}{R_{n,k}}\ \ge\ \left(1+\frac{1}{N-k}\right)^d,
\qquad
\frac{R_{n,k}}{R_{N,k+1}}\ \ge\ \left(1+\frac{1}{k}\right)^d. \tag{1}
$$

Both constants are sharp: for $r=d$ one has $a_{h,k}=\binom hk^d$ and both are equalities. Thus even where we do not know how to interlace the roots, we can interlace their inverse-ratio approximations at every height.

Let $C_h(v)$ count arrays of column margins $v=(v_1,\ldots,v_d)$; set it to zero at impossible margins. Deletion of ones makes its positive support a down-set in the nonnegative box. We use only the **distinct-column** part of the known margin inequality: for $i\ne j$,

$$
C_h(v)C_h(v+e_i+e_j)\le C_h(v+e_i)C_h(v+e_j).
$$

Equivalently, the extension ratio $U_h(v,i)=C_h(v+e_i)/C_h(v)$ decreases weakly when other margins increase with $v_i$ fixed, comparing positive denominators along the down-set. For clarity, the [array proof of the margin inequality](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/orientation-normalization.md) applies [Kahn–Neiman, Lemma 8](https://arxiv.org/pdf/1001.0610). Here is the reduction. Color the two arrays in a product red and blue. In each of columns $i,j$ give the smaller margin an occupied dummy cell in a private extra row, equalizing the two quotas. For each column fix the doubly occupied rows and the rows occupied in exactly one color, and pair the exclusive rows across colors. If there are $2b$ exclusive rows in a column, the multiplicity of the refinement is $b!$ for either product. Fix the unordered pairs and orient them from red to blue. At a real row of degree $H$ with $c$ common cells, both outdegree and indegree must be at least $\max(0,H+c-r)$; this enforces both caps. At the two degree-one dummies the left product forces both edges out, the right product one out and one in. The orientation lemma says the count cannot decrease on this change: the old outdegree bound dominates each of the new bounds pointwise, and their sum is unchanged. Sum over the paired data with the reciprocal refinement multiplicities. Nothing here asserts stability of the row polynomial.

Now fix $v,i$ with $C_n(v+e_i)>0$. Condition the last row at height $N$ to have support $S$, $|S|\le r$, then remove it. With $i\notin S$, the margin $v-\mathbf1_S$ is below $v$ in the other coordinates. Hence, term by term,

$$
C_n(v+e_i-\mathbf1_S)\ \ge\ U_n(v,i)\,C_n(v-\mathbf1_S).
$$

Summing counts arrays in which the last bit of column $i$ is **zero**. By exchangeability of the $N$ rows its fraction at margin $w$ is $(N-w_i)/N$. We obtain

$$
U_N(v,i)\ \ge\ \frac{N-v_i}{N-v_i-1}\,U_n(v,i).
$$

For the second comparison start instead at $w=v+\mathbf1$, and keep supports with $i\in S$. The old margin $w-\mathbf1_S$ now agrees with $v$ at $i$ but is **above** $v$ elsewhere. Thus

$$
C_n(w+e_i-\mathbf1_S)\ \le\ U_n(v,i)\,C_n(w-\mathbf1_S).
$$

This time the last bit is **one**, with fraction $w_i/N$. The result is $U_n(v,i)\ge (v_i+2)U_N(w,i)/(v_i+1)$ whenever the latter extension is defined. Impossible summands cause no problem: a negative coordinate in the zero-bit comparison is away from $i$ and persists on both sides; in the one-bit comparison an infeasible nonnegative base cannot admit an extension.

Increase each column in turn on the path from $(k-1)\mathbf1$ to $k\mathbf1$. At each step the coordinate being raised is still $k-1$. Multiplying the zero-bit bounds gives the first inequality of (1); multiplying the one-bit bounds, with the second path shifted by $\mathbf1$, gives the second. Feasibility of the terminal margins in each claimed inequality gives positive counts on its paths.

Multiplying successive bounds in (1) recovers the single-row curvature estimate at every internal quota of either $h=n$ or $h=N$:

$$
\frac{R_{h,j}}{R_{h,j+1}}\ \ge\
\left[\left(1+\frac1j\right)\left(1+\frac1{h-j}\right)\right]^d. \tag{2}
$$

For the new row insert $R_{n,j}$, which exists since $j<D_N$; for the old row insert $R_{N,j+1}$. In particular the $R_{h,j}$ decrease. The gain in (1) is that the two factors in (2) are assigned separately to the two gaps **between** heights.

## 2. Localizing zeros from coefficient ratios

For a polynomial $F(z)=\sum_{j=0}^D f_jz^j$ with positive coefficients and decreasing ratios $R_j=f_j/f_{j-1}$, fix $s\le D$. Suppose $R_j/R_{j+1}\ge T$ for $1\le j\le s$ with $j<D$. For $1<\lambda\le2$ and $T>\lambda^2/(\lambda-1)$, each interval

$$
I_j=\left(\frac1{\lambda R_j},\,\frac{\lambda}{R_j}\right),\qquad 1\le j\le s,
$$

contains the modulus of a negative root. Indeed, at $t=1/(\lambda R_j)$ the term of $F(-t)$ of index $j-1$ has adjacent magnitudes, relative to its own, at most $1/\lambda$ and $\lambda/T$. Their sum is less than one. On each side the magnitudes continue to decrease outwards, so the corresponding alternating tail costs at most its first term. At $t=\lambda/R_j$ the index $j$ dominates by the same argument. Missing neighbors cost zero. The two signs are opposite. The intervals are disjoint because $T>\lambda^2$. For $s=D$ this gives the full degree of distinct negative roots.

For a prefix $0<s<D$, if also $T\ge16$, then on $|z|=3/R_s$ the term of index $s$ dominates the sum of the absolute values of all other terms: the relative sum is at most

$$
\sum_{\ell\ge1}3^{-\ell}+\sum_{\ell\ge1}(3/T)^\ell<1.
$$

Rouché's theorem gives exactly $s$ roots inside, counted with multiplicity. They are precisely the roots already located in $I_1,\ldots,I_s$. This also applies at each shorter prefix satisfying the hypotheses.

## 3. Full alternating order in the two sectors

If all the within-row gaps satisfy the localization test, it suffices that both cross-row factors in (1) be at least $\lambda^2$. Then the intervals for the two full lists are disjoint in the asserted alternating order. Constant rows need no interval. Take $n\ge1$ since $n=0$ is immediate.

For $2d\ge N+1$, use $\lambda=5/4$. The right side of (2) is at least $(1+2/N)^{2d}$: the product in brackets is $1+(h+1)/(j(h-j))\ge(1+2/h)^2$. Since $\log(1+x)>2x/(2+x)$ for $x>0$, this gives a within-row bound greater than $e^2>25/4=\lambda^2/(\lambda-1)$. Each cross factor is at least $(1+1/n)^d>\exp(d/N)>\lambda^2$.

In the second sector use $\lambda=1+d/(4N)<5/4$. Each cross factor is at least $1+d/n>\lambda^2$. An internal index has $j+1\le Nr/d$, so (2) exceeds $\exp(d/(j+1))\ge\exp(d^2/(Nr))\ge8N/d$. This exceeds $\lambda^2/(\lambda-1)$, as required.

## 4. A growing prefix with no height bound

Assume $T=64(m+1)\le(1+1/m)^d$. By (2) the localization test holds through $s_h=\min(m,D_h)$ in each row with $\lambda=1+1/(8(m+1))$: one has $T>\lambda^2/(\lambda-1)$. Thus the two prefixes consist of the nearest roots even if other roots are nonreal. For each available comparison $\alpha_k,\beta_{k+1}$ within the prefixes, the second factor in (1) is at least $T$, so $\alpha_k<\beta_{k+1}$. What remains is $\beta_k<\alpha_k$.

If $N\le2d(m+1)$, the first factor in (1) is at least $1+d/(N-k)>1+1/(2(m+1))>\lambda^2$, so the intervals again suffice. At larger heights this gap can be arbitrarily close to one; localization of the two rows separately is not enough. Instead we evaluate the old row at a root of the new one.

Write $B_j=a_{N,j}$ and $g_j=a_{n,j}/B_j$ on the new support (zero numerator allowed). This ratio is the probability of an **empty last row** at quota $j$. The expected row sum is $dj/N$, so

$$
0\le 1-g_j\le dj/N.
$$

Take any $1\le k\le\min(m,D_n)$. Since $N>2d(m+1)$, $g_{k-1}>1/2$. The first inequality of (1) gives $g_k/g_{k-1}\le(1+d/N)^{-1}$, hence $g_{k-1}-g_k>d/(4N)$.

At $t=\beta_k\in I_k$ for the new row set $w_j=B_jt^j$. Subtract $g_{k-1}P_N(-t)=0$ from $P_n(-t)$. The term at $k-1$ disappears; the term at $k$ has sign $(-1)^{k-1}$ and magnitude greater than $(d/(4N))w_k$. Put $\rho=2/T$. The gap estimates at $k-1,k$ and monotonicity of all further ratios give

$$
w_{k-1-\ell}\le2\rho^\ell w_k,\qquad
w_{k+\ell}\le\rho^\ell w_k\qquad(\ell\ge1)
$$

for indices present. Indeed $w_{k-1}/w_k<\lambda\le2$; stepping one more index away on either side costs at most $\lambda/T$. At the endpoints the missing tail is empty. The remaining terms have multipliers $|g_j-g_{k-1}|\le(d/N)\max(j,k-1)$. Their total magnitude divided by $(d/N)w_k$ is at most

$$
\frac{3k\rho}{1-\rho}+\frac{\rho}{(1-\rho)^2}
\le\frac{3k+2}{32(m+1)-1}<\frac14 .
$$

Consequently $P_n(-\beta_k)$ has sign $(-1)^{k-1}$. For $k>1$ we already have $\alpha_{k-1}<\beta_k$. Also $\beta_k<\lambda/R_{N,k}\le\lambda/R_{n,k}$ by (1). Through that right endpoint of old interval $I_k$ there are exactly $k$ old roots, by localization and the disk count (or the degree when $k=D_n$). They are simple and negative. Starting from $P_n(0)=1$, the sign at $\beta_k$ therefore places it strictly **before** $\alpha_k$. This proves the second theorem.

## 5. The second root at the remaining widths

We now prove the two-root conclusion **without a width condition**. The earlier theorem takes care of $d\ge13$ because $(3/2)^{13}>192$. For smaller widths we exploit the fact that a sign at the second root can be certified using just three nonconstant coefficients, even when the degree is unbounded.

First let $4\le d\le12$. In a row $F$ of degree at least two write $R_j=f_j/f_{j-1}$ and $Q_j=R_j/R_{j+1}$ at internal indices. The second root has modulus in

$$
\left(\frac{3}{4R_2},\,\frac{3}{2R_2}\right). \tag{3}
$$

Indeed $Q_j\ge(1+1/j)^4$ by (2). At $t=u/R_2$, the terms of $F(-t)$ of indices one and two have magnitudes $w_1=f_1t=uQ_1$ and $u w_1$. For $u=3/4$, truncating after the quadratic term gives an upper bound $1-w_1/4<0$. For $u=3/2$, truncating after the cubic gives a lower bound $1+w_1(-1+u-u^2/Q_2)>0$; omit the last summand inside the parentheses if the cubic is absent. The tails alternate with decreasing magnitudes by (2). Thus there are negative roots before and inside (3). For degree two this exhausts the zeros. For higher degree, on the circle of radius $\sqrt{Q_2}/R_2$ the immediate neighbors of the quadratic term each have relative magnitude at most $4/9$. The constant term contributes at most $(4/9)^2/16=1/81$. Beyond the cubic each further step costs at most $(4/9)(3/4)^4=9/64$ (if the degree is three this tail is empty). Since

$$
\frac{4}{9}+\frac1{81}+\frac{4/9}{1-9/64}<1,
$$

Rouché counts exactly two zeros in the disk, which contains (3). These are therefore the first two, both simple.

The [all-height first-root theorem](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/first-root.md) gives $\beta_1<\alpha_1$ and puts every other new zero outside the old first modulus. It remains to prove $\beta_2<\alpha_2$ when the old degree is at least two. Set $A_j=a_{n,j}$, $B_j=a_{N,j}$ and $\delta_j=B_j-A_j$, extending both coefficient lists by zeros. If $R_{N,2}\ge2R_{n,2}$, (3) already separates the second roots. Otherwise throughout the old interval (3) we have $t<3/R_{N,2}$.

The fraction $\delta_j/B_j$ of arrays using the last row lies between $j/N$ (one specified column hits) and $dj/N$ (union bound) at each positive quota on the new support. For $j\ge3$ with $B_{j+1}>0$, multiplying (2) along the new row gives $R_{N,j+1}/R_{N,2}\le(2/(j+1))^d$. Thus

$$
t\,\frac{\delta_{j+1}}{\delta_j}
<3d\,\frac{j+1}{j}\left(\frac{2}{j+1}\right)^d
\le\frac{4d}{2^d}\le1.
$$

It follows that $P_N(-t)-P_n(-t)\ge t(-\delta_1+t\delta_2-t^2\delta_3)$. This quadratic in parentheses is concave in $t$, so it suffices to check positivity at the two endpoints of (3) for the old row. For $u=p/q$ equal to $3/4$ or $3/2$, the endpoint condition, after multiplication by $(q A_2)^2$, is

$$
F_{p,q}(n)=-\delta_1(q A_2)^2+\delta_2pq A_1A_2-\delta_3(p A_1)^2>0. \tag{4}
$$

**Exact positivity certificate.** Each $A_k$ is a polynomial in $n$ of degree at most $dk$: choose the $\ell$ nonempty rows and fill them. In the basis $\binom{n}{\ell}$ its coefficient is the equal-margin coefficient of $(e_1+\cdots+e_r)^\ell$. Hence $\delta_k$ has degree at most $dk-1$, and (4) has degree at most $5d-1$. Set $n_0=\lceil2d/r\rceil$, the first old row with a quadratic term. For every $4\le d\le12$, $1\le r\le d$ and both $(p,q)$, the checker verifies

$$
\Delta^i F_{p,q}(n_0)>0\qquad(0\le i<5d),\qquad
\Delta F(n)=F(n+1)-F(n).
$$

These are **6,360 integer inequalities**. To reproduce them, the checker removes a nonempty row from the remaining margins: if $g_j$ columns have residual margin $j>0$ and $b_j$ of them lose a unit, there are $\prod_j\binom{g_j}{b_j}$ choices, with $1\le\sum_j b_j\le r$. The empty list of positive margins has one fill with zero further rows. This computes all the needed binomial-basis coefficients for $k=1,2,3$. Evaluating at $n_0,\ldots,n_0+5d$ gives the samples for (4) and its full difference table. The Newton expansion at $n_0$ has basis $\binom{n-n_0}{i}$, so its positive constant and positive further coefficients prove (4) for **all** integers $n\ge n_0$, not only at the sampled heights.

The checker also reconstructs every input polynomial by inclusion–exclusion within each column, independently of the margin recursion. Label the $k$ occurrences and exclude their pair coincidences. If $X,Y,Z$ mark blocks of weights 1, 2, 3, the signed block patterns for one column are $X$, $X^2-Y$, and $X^3-3XY+2Z$ respectively: in the last case two or three pair equalities both force a triple. Raise the corresponding expression to power $d$. For each resulting collection of labeled blocks count placements onto $\ell$ nonempty rows, removing arbitrary blocks of total weight between 1 and $r$ for the last row. The signed sum divided by $(k!)^d$ agrees at each $\ell$ with the first computation.

In particular $P_N(-\alpha_2)>P_n(-\alpha_2)=0$. Just past its simple first root the new row has negative sign, and $\beta_1<\alpha_2$. It must cross again before $\alpha_2$, giving $\beta_2<\alpha_2$. This completes the missing comparison.

For completeness, $d=2,3$ use previously known families. At full rank, the weak interlacing of $(1+q)^n$ and $(1+q)^N$ passes to their $d$-fold coefficientwise powers by [Garloff–Wagner, Theorem 4](https://www-home.htwg-konstanz.de/~garloff/Garloff_Wagner_Hadamard_Products.pdf). Parts (a) and (c) give simple, coprime negative roots for $d\ge2$: unequal degrees and nonzero constants exclude the proportional and shifted-proportional exceptions. At corank one use the [all-height strict interlacing proof](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/no-full-row.md). At rank one the coefficients are $h!/((h-dk)!(k!)^d)$, interpreted as zero for $dk>h$. Thus $P_n=P_N-(d/N)qP_N'$; simplicity of the negative roots from the [rank-one Jacobi multiplier argument](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/finite-linear-reduction.md) excludes common roots in Ding's interlacing, and the displayed derivative identity puts the new rightmost root first.

**Verification.** Run the accompanying checker with Python 3 in isolated mode. It proves the finite difference inequalities used in (4) from the labeled-array counts, checks (1) at and away from equality, and checks strict alternation directly on example rows by signed Euclidean chains. The unbounded-height step is the Newton expansion; the width and prefix theorems in Sections 1–4 are analytic.

## Full interlacing in four columns

For every $n\ge0$ the zeros of $P_n^{(2,4)}$ and $P_{n+1}^{(2,4)}$ are simple, negative and strictly alternate, starting with the new row in order of increasing modulus. In particular **strict consecutive interlacing holds for every cap in every dimension $2\le d\le4$**, by the endpoint and corank-one results above. At $d=1$ there is weak interlacing with repetitions. It is interlacing, **not** the single-row real-root count for $U_{2,4}$, that is established here. The latter count was proved in [ProgramComputer's four-column paper](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/proof.md). We use its explicit saddle estimates.

Write $P=P_n^{(2,4)}$, $B=P_{n+1}^{(2,4)}$, $D=B-P$, $m=\lfloor n/2\rfloor$. In the variable $q=-t^4$, $t>0$, it suffices to locate $m$ simple roots of $P$ in order and show that $B$ has sign $(-1)^j$ at root number $j$. Indeed $B(0)=1$, and the leading sign of $B$ accounts for one more root after the last old root if its degree increases.

### Finite prefix and low-root certificates

For $0\le n<533$ the exact verifier constructs disjoint brackets of the old roots in the variable $-q$, evaluating both polynomials at dyadics. For each old root $j$, the old brackets have endpoint signs $(-1)^{j-1},(-1)^j$ and both endpoints have new sign $(-1)^j$ (an exact singleton old root also suffices). The complementary gaps, including the first and, for a degree increase, the last, exhaust the new degree. This proves strict alternation and supplies the brackets to refine for the following pair. The prefix accounts for 70,756 old roots. There is no assumption about the accuracy of numerical roots. The sign routine rounds a scaled Horner recurrence with argument of modulus at most one, reversing first if necessary. The error is at most one integer unit per step; a value inside that error bound triggers an exact denominator-clearing evaluation.

For $n\ge533$, the verifier gives forty disjoint brackets $(l_j,u_j)$ in the $t$ variable, each endpoint of the form $y/(16n-s)$. The right endpoints are the earlier paper's [lower-edge grid](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/certificates/lower.jsonl). It establishes the following four signs on each bracket; in this table the argument is $-t^4$.

| Function | $t=l_j$ | $t=u_j$ |
|---|---|---|
| $P$ | $(-1)^{j-1}$ | $(-1)^j$ |
| $D$ | $(-1)^j$ | $(-1)^j$ |

Here and below a pair of equal signs alone does **not** exclude internal roots. We will exhaust the degree of $D$ *outside* the brackets.

For the certificate calculation, label the $k$ occurrences in each column. A row with two entries pairs labels from different columns. Write $M_{k,p}$ for the number of matchings of size $p$ on the four parts of $k$ labels each. The binomial-basis coefficient of $a_{n,k}$ at index $h=4k-p$ is $M_{k,p}h!/(k!)^4$: inject the matched pairs and singletons into $h$ selected row labels. To compute the matchings, when appending a part of size $k$ to $c$ old parts, a matching of size $p$ has $\binom{ck-2p}{i}(k)_i$ extensions with $i$ new edges. Here $0\le c\le3$. The verifier uses these integer coefficients for both the finite prefix and the all-height test.

For a desired sign $\epsilon$, truncate the alternating sum at an $M$ with $(-1)^M=-\epsilon$. At each endpoint the absolute terms decrease beyond $M$. For $P$ this follows by deleting an entry in each column of an array of quota $k+1$. For $D$ the last row must remain nonempty: keep its bit in one specified occupied column (choose the first such column in the starting array), and delete one of the other $k$ bits of that column. The other columns each have $k+1$ choices. The resulting array and the tuple of deleted row labels recover the original. Thus for either sequence $b_k$ of coefficients,

$$
k(k+1)^3 b_{k+1}\le(n+1)^4 b_k.
$$

The test $M(M+1)^3(16n-s)^4>((n+1)y)^4$ at $n=533$ suffices since $s\ge-16$. The signed tail after $M$ is therefore nonnegative after multiplication by $\epsilon$. Clearing $(16n-s)^{4M}$ in the signed partial sum gives a polynomial in $n$ of degree at most $4M$ for $P$ and $4M-1$ for $D$, since $[q^k]D=\Delta a_{n,k}$. In all 160 tests every Newton coefficient about $n=533$ through the stated degree is strictly positive (50,320 integer comparisons). The binomial expansion proves the signs for every integer $n\ge533$. Positivity of the denominators and ordering of the nodes are linear tests after cross multiplication.

### Comparing both rows in the saddle range

Set $\zeta=e^{i\pi/4}$, $S=1+4\zeta t+6it^2$, $\Lambda=(2\zeta t+4it^2)/S$, $\phi=\arg S$, and $\Psi=n\phi-\tfrac32\arg\Lambda$. Arguments are principal. The phase $\Psi$ increases strictly: $\tan\phi=(2\sqrt2t+6t^2)/(1+2\sqrt2t)$ increases, and

$$
\tan(\arg\Lambda)=\frac{\sqrt2+4t+2\sqrt2t^2}{\sqrt2+8t+14\sqrt2t^2+24t^3}
$$

decreases, by pairing terms in the derivative (the coefficient ratios decrease strictly). The earlier [phase join](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/proof.md#the-transition-to-node-41) gives $u_{40}=718/(16n-507)<1/5$, $nu_{40}>40$ and $\Psi(u_{40})<41\pi$.

We need the sign of $B$ at roots where the principal **cosine vanishes up to an error**. Simply bounding the two unweighted cosines separately loses the phase difference near zero. Instead use the amplitude $(R-\Re S)/\Im S$ in the same integral. In the [three-angle coordinates](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/central.md), let $p\in[-\pi/2,\pi/2]^3$, $Q=\sum p_i^2$, $U=\sum\cos^2p_i$, $C=\prod\cos p_i$, $H_s=\prod\sin p_i$, and $\Omega=\{U\ge3/2\}$ within this cube. On the two lifts

$$
R_\pm=1\pm4\zeta t(C-iH_s)+4it^2(U-3/2).
$$

The real part of the integral of $(R_+^n+R_-^n)/\pi^3$ on $\Omega$ is $P(-t^4)$, by the torus coefficient extraction. Inserting $W_\pm=(R_\pm-\Re S)/\Im S$ therefore gives $(B(-t^4)-\Re S\,P(-t^4))/\Im S$. At the principal saddle $W_+=i$, changing the leading normalized real term from $\cos\Psi$ to $-\sin\Psi$.

Here are explicit errors for this replacement. Write $H=|\Lambda|$; normalize integrals of $(R_\pm/S)^n$ by the magnitude $(\pi/(nH))^{3/2}$ of the principal Gaussian integral. The phase of $S^n$ is restored before taking the real part. Everywhere $|W_\pm|\le K=1+\sqrt2$ by $C^2+H_s^2\le1$ and $\Im S=2\sqrt2t+6t^2$. Also

$$
|W_+-i|\le 6Q/5 .
$$

Indeed $1-C\le Q/2$, $|H_s|\le(3-U)/3\le Q/3$ and $|R_+-S|\le4t(1-C+|H_s|)+4t^2(3-U)$. Where $|R_+/S|\le e^{-aQ}$, the extra error for replacing $W_+$ by $i$ on that region is at most $(9/5)(H/a)^{3/2}/(na)$, by integrating $Qe^{-naQ}$ over all three-space.

* For $t\le1/5$, $T=nt\ge40$, the [small-parameter estimates](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/small.md#integrated-error) bound the total unweighted error by $2/5$ **as a sum of absolute bounds** on the local symmetrized difference and the tails. On $Q\le1/2$ use the same local integral multiplied by $i$, plus the extra error with $a=3t/4$, $H\le2t$. In the actual plus tail and minus integral one only needs to multiply their old bounds by $K$. Those two tails together cost less than $1/20$ before multiplication: in the cited formulas their bounds decrease with $T$ and at $40$ are at most

$$
11\cdot7/2500+23\cdot9/20000+5000/20000^2<1/20.
$$

Here we used the given Gaussian tail bound $G_1(x)\le(x^{-1/2}+2\sqrt{x})e^{-x}$ at $x=25/3,10$, and the minus bound $(2\pi T)^{3/2}e^{-T/2}$. Thus the weighted error is less than $2/5+(K-1)/20+(9/5)(8/3)^{3/2}/30<3/4$.
* For $1/5\le t\le38/7$, the [compact error bound (5)](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/proof.md#the-compact-interval) on the sum of the four unweighted errors is $E=33827/100000$. Use the original complex Gaussian comparison multiplied by $i$ on $Q\le1/4$. There $a=(37/50)\Re\Lambda\ge(37/75)t/(1+t)$ and $H/a<2$. Bound the absolute weighted tails by $K$ times the corresponding old bounds. The total weighted error is less than

$$
K E+\frac{9}{5}\frac{2^{3/2}}{533(37/75)/6}<0.935.
$$

In both estimates the local error used from the earlier proof bounds the complex difference after averaging $p$ and $-p$, not only its real part. The new $W_+-i$ error is bounded before averaging, so it needs no odd-term cancellation.

At any old root in these ranges, the unweighted bound gives $|\cos\Psi|<0.4$ in the first case and $|\cos\Psi|\le E$ in the second. The weighted errors are respectively less than $\sqrt{1-0.4^2}$ and $\sqrt{1-E^2}$. Thus $B$ at that root has sign $-\operatorname{sgn}(\sin\Psi)$.

### The upper end and the root count

For $t\ge38/7$ let $\alpha=\pi/2-\phi$ and $v=1/t$. We use the earlier [upper estimate (2)](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/four-columns/upper.md#comparison-with-the-central-phase), which retains the modulus of the secondary saddle. At height $h\ge200$, after a positive normalization the difference from $\cos(h\phi)$ is bounded by $z+(1+z)5\eta/2$, where $z\le e^{-3hv/4}$, $\eta<3/32$. Also $0<\alpha<v/2$ and $0<\tfrac32\arg\Lambda<21/152$.

Stop at $t_{\rm end}$ defined by $n\alpha=1$ for even $n$ and $n\alpha=2$ for odd $n$. It exists above $38/7$: there $\alpha=\arctan((cv+v^2/6)/(1+cv))$ with $c=\sqrt2/3$, so at $v=7/38$ one has $n\alpha>2$; then $\alpha$ decreases to zero. For $38/7\le t\le t_{\rm end}$, $n\alpha\ge1$, whence $z<e^{-3/2}<9/40$ for **both** heights. Both errors are less than $0.52$. At a zero of $P$ this gives $|\sin(n\phi)|>0.85$. Since $\cos\phi<0.1$ and $\sin\phi>0.99$, the main term $\cos((n+1)\phi)$ has sign $-\operatorname{sgn}(\sin(n\phi))$ and modulus at least $0.99\cdot0.85-0.1\cdot0.52>0.52$. The shift from $n\phi$ to $\Psi$ is less than $0.14$, so it does not change the sine sign there. This proves the same sign rule for $B$ through $t_{\rm end}$. At $t_{\rm end}$ itself the old main cosine is $(-1)^m\cos 1$ or $(-1)^m\sin 2$, so $P$ has sign $(-1)^m$ and $(m-1)\pi<\Psi(t_{\rm end})<m\pi$.

Use $u_{40}$ if $\Psi(u_{40})\ge40\pi$, otherwise the later point with phase $40\pi$, as the start of the remaining sign nodes. Its old sign is positive. At phase $j\pi$ for $41\le j<m$, the old sign is $(-1)^j$: this follows from the unweighted bounds in the first two ranges and the upper bound with $|n\phi-\Psi|<0.14$ in the last. With $t_{\rm end}$ for the final sign, these nodes supply one root of $P$ in each remaining phase strip $((j-1)\pi,j\pi)$, $41\le j\le m$. Together with the forty brackets this exhausts the degree. Thus at each such root $B$, and hence $D$, has sign $(-1)^j$.

Finally $D(0)=0$. In increasing $t$, consecutive low brackets force 39 distinct roots of $D$ in their gaps. From the last low bracket to old root 41 there is another, and all consecutive high old roots force one between them. This is $m-1$ nonzero roots outside the low brackets. For odd $n$, $D$ has the positive leading coefficient of $B$ at degree $m+1$, so there is also a root beyond old root $m$. Counting the zero at the origin exhausts $\deg D\le\deg B$ in either parity (the map $t\mapsto-t^4$ is injective on $t>0$). No low bracket can contain any zero of $D$. Its certified endpoint signs therefore give $B(-t^4)=D(-t^4)$ with sign $(-1)^j$ at **every** low old root as well. This is the required full alternation.

### Why the direct stability lift to five columns fails

Mark the fifth bit by a variable $u$. Before requiring its margin to agree with the first four, the first-four balanced enumerator is the equal-exponent diagonal in those four variables of

$$
\big(F_r(x)+u F_{r-1}(x)\big)^n,\qquad F_j=1+e_1+\cdots+e_j.
$$

Retain $q^k$ for common margin $k$. One might try to deduce the five-column case by real stability of this bivariate polynomial in $u,q$. This premise already fails at $n=4$ for both open caps. At $u=-5/4$, extracting the factor $(1+u)^4=1/256$ weights each row of size $r$ by $-4$ and every smaller row by $1$. The resulting polynomials, before the factor $1/256$, are

$$
1+24q+23040q^2\quad(r=2),\qquad
1+12q+2778q^2+6144q^3\quad(r=3).
$$

These counts can be obtained by four multiplications by $F_{r-1}-4e_r$, as checked by the verifier. Both violate $p'(0)^2-p(0)p''(0)\ge0$, necessary for a real-rooted polynomial by its logarithmic derivative. A real specialization of a real-stable polynomial is real-rooted or vanishes identically. This excludes that lift, not the five-column diagonal itself.

## Lean verification and a shorter proof for the second root

The files under `lean/Conjectures/BalancedArrays/` prove the main four-column theorem as well as the first-two, growing-prefix and sector theorems above. All theorem names below are in the `BalancedArrays` namespace. `a_card` identifies the coefficients with the cardinalities of subtypes of Boolean matrices; `Params.coeff` and `Params.deg` give every coefficient of $P$ and its exact degree. `sharp_miss` and `sharp_hit` are (1) with denominators cleared. The root statements use `Alternates`: the two list lengths are clipped to the degrees, the positive numbers in the lists are moduli of negative zeros with nonzero derivative, and every remaining complex zero has strictly larger modulus than every listed one. The lists are indexed from zero in Lean.

* `Params.wide` and `Params.log_sector` give full strict interlacing in the two sectors.
* `Params.growing` gives the growing prefix of Section 4.
* `first_two` gives the first two available roots at every height, width $d\ge2$ and cap. The large-width part (`Params.first_two`, $d\ge4$) uses no Newton tables.
* `rank_one`, `corank_one` and `full_rank` give full strict interlacing in all three boundary families at arbitrary width. Thus `small` gives the full two-, three- and four-column statement **except** $U_{2,4}$.
* `two_columns` proves both caps by the same recurrence. With $A=1$ for cap one and $A=1+q$ for cap two, row removal in the enumerators of arbitrary column difference yields

$$
(n+2)P_{n+2}=(2n+3)A P_{n+1}-(n+1)(A^2-4q)P_n .
$$

At any negative root of $P_{n+1}$ this reverses the sign of $P_n$. Induction by sign brackets then gives strict interlacing.

`U24.through80` verifies every consecutive pair in the remaining four-column case $U_{2,4}$ through old height 80. `four_cap_two` proves that case for **all** heights, using a different proof from the saddle and finite certificates above. Finally, `through_four` gives full strict consecutive interlacing for every $2\le d\le4$, every $1\le r\le d$ and every height, with no additional hypotheses. The all-width results remain partial; the unrestricted conjecture is not claimed.

### Counting zeros without a contour integral

The formal proof uses a polynomial division argument (`Disk.initial`) in place of Rouché. Suppose $s$ distinct negative roots $-u_i$ have been located, $U=\sum_i u_i$, and $f_{j+1}\le B f_j$ for $j\ge s$, where $B\ge0$, $f_s>0$, all coefficients are nonnegative, and $UB\le3/8$. After dividing out $k$ factors $z+u_i$, with $V$ the sum of those $k$ moduli, the quotient coefficients satisfy

$$
f_{j+k}-V f_{j+k+1}\le q_j\le f_{j+k}\qquad(j+k\ge s).
$$

Indeed each lower bound is nonnegative. For the next division, $w_j=q_{j+1}-u w_{j+1}$, so backward induction from the vanishing tail proves the bounds with $V+u$. The final constant term is at least $5f_s/8$. On $B|z|\le3/8$ the sum of the absolute values of its nonconstant terms is at most $(3/5)f_s$. Hence there are no other zeros there, not even extra multiplicity at any listed zero. With $B=0$ this exhausts the whole plane. For the windows of Section 2, $T\ge5$ and $\lambda\le3/2$ give $UB\le\lambda/(T-1)\le3/8$ with $B=R_{s+1}$ (zero if $s$ is the degree).

### A uniform sign estimate in place of (4)

Assume $d\ge4$. In view of the first full sector we need only $x=d/N\le1/2$. Take $\lambda=11/8$ and $T=81/16$ for the first two roots. The second cross-height gap in (1) separates $\alpha_1$ from $\beta_2$ whenever both are present. To put $\beta_k$ before $\alpha_k$, it suffices to show that $P_n(-\beta_k)$ has sign $(-1)^{k-1}$. Indeed $\beta_k$ lies below the old right endpoint by (1), so we can locate the old root to its right, using the old left endpoint instead if that is already farther than $\beta_k$.

Use $g_j$ from Section 4. On the new support $1-jx\le g_j\le1$ and $(1+x)g_{j+1}\le g_j$ whenever both indices occur, by (1) and the empty-row bound. Write $w_j=a_{N,j}t^j$, $t=\beta_k$. Subtract $g_{k-1}P_N(-t)$ from $P_n(-t)$. With $G_j=g_{k-1}-g_j$ and $\Delta=G_k$, the difference is $-\sum_j(-1)^jG_j w_j$. For $k=1,2$,

$$
(1+x)\Delta\ge xg_{k-1}\ge x(1-x),\qquad \Delta\ge x/3.
$$

For $j\ge k$ on support, $\Delta\le G_j\le jx$. Thus the magnitudes $G_jw_j$ decrease once $3(j+1)tR_{N,j+1}\le1$; the latter left side decreases by (2). For $k=1$ the test holds strictly from $j=1$, since $tR_{N,2}<\lambda/16$. This proves the first sign. For $k=2$ it holds from $j=4$ since $tR_{N,5}\le\lambda(2/5)^4$. Missing terms are zero, so it remains only to prove

$$
(1-g_1)w_0+G_3 w_3 < \Delta w_2.
$$

By (1)–(2), $R_{N,1}/R_{N,2}\ge16(1+x)$ and $R_{N,2}/R_{N,3}\ge(81/16)(1+x)$ when defined. Hence $16(1+x)w_0\le\lambda^2w_2$ and $(81/16)(1+x)w_3\le\lambda w_2$. We have $G_3\le g_1$, and also $G_3\le3xg_1$: for $3x\le1$ use $g_3\ge1-3x\ge(1-3x)g_1$. Since $(1+x)\Delta\ge xg_1$, the total cost relative to $\Delta w_2$ is at most

$$
\frac{121}{1024(1-x)}+\frac{22}{81}\min(3,1/x)<1 .
$$

For $x\le1/3$ substitute $1/3$ in the first term. On $[1/3,1/2]$ multiply through by $x(1-x)$ and check the concave difference at the endpoints. This proves the second sign uniformly in height, width and cap in the stated range.

### How the formal proof treats the boundary ranks

These arguments use the following elementary interlacing transfers, included in the Lean files rather than taken as external results. Write $p\prec q$ for the strict order starting with $q$ in increasing modulus, with positive constant and leading coefficients, and with $\deg p\le\deg q\le\deg p+1$. The empty lists are permitted. Three useful operations are:

1. **Delay.** Suppose $\deg W_t=\lfloor t/h\rfloor$, $h\ge2$, and the nonconstant rows satisfy $W_t=a_t W_{t-1}+b_t z W_{t-h}$ with $a_t,b_t>0$. Assume positive constant and leading coefficients. Then $W_i\prec W_j$ for $i<j<i+h$. Induct on $j$. For $j\ge h$, at each negative root of $W_i$, the signs of $W_{j-1}$ and $zW_{j-h}$ agree by earlier interlacings (the first summand vanishes if $i=j-1$). The latter is nonzero and the signs alternate starting negative. Bracket from zero, adding the far endpoint when needed. This is `delayed`.
2. **Falling factorial.** Write $T_N$ for multiplying coefficient $k$ by $N^{\underline{k}}=N!/(N-k)!$, zero past $N$. With input degrees bounded by the respective subscripts, $p\prec q$ implies $T_n p\prec T_{n+1}q$ and $T_N p\prec T_N q$. To see this, for $N=n+1$ and $q=(z+a)f$ one has

$$
T_N q=a T_N f+N z T_n f=(a+Nz)T_N f-z^2(T_N f)' .
$$

   Thus $T_N f\prec T_N q$ by induction on the roots of $q$, starting with constants and testing at the roots of $T_N f$. At a negative root of $T_N q$, both $T_N f$ and $T_n f$ have the same strict sign as $(T_N q)'$, for **each** deleted root $-a$. The polynomial $T_n q$ has that sign too, since $T_n q=T_N q-z(T_N q)'/N$. Now $p=cq+\sum_a b_a q/(z+a)$ with $c\ge0$ and $b_a=p(-a)/q'(-a)>0$, by evaluation at the roots and comparison at the top degree. This gives the claimed transfers by linearity and sign bracketing; constant cases are immediate. See `residues`, `Around.lifted` and `Around.same`.
3. **Factorial division.** Reverse both polynomials in their own degrees, apply the falling-factorial maps at those degrees, then reverse back. Reversal swaps the roles when degrees tie and preserves them otherwise. The result divides coefficients by $k!$ up to an overall positive factor (`Around.divide`).

At full rank the coefficients are $\binom nk^d$. Starting from two columns, applying $T_n$, reversing, then applying $T_n$ again gives $n!$ times the next width, so the two-height transfer proves all widths. At rank one, the coefficients are $n^{\underline{dk}}/(k!)^d$. First use the delay argument on the coefficients $n^{\underline{dk}}/k!$: these rows satisfy $W_n=W_{n-1}+d(n-1)^{\underline{d-1}}zW_{n-d}$. Divide by $k!$ another $d-1$ times.

For corank one we flatten the recurrence of [the no-full-row proof, equation (2)](https://github.com/ProgramComputer/open-math-research/blob/e6724cb96ff30e8469b7bbc54208666623ce74f6/topics/balanced-arrays/no-full-row.md) rather than using a spectral theorem. Write $s=d-1$, set $W_t=1$ for $0\le t\le s$, and take

$$
W_{t+1}=(1+\lfloor t/s\rfloor)W_t+zW_{t-s}\qquad(t\ge s).
$$

The delay is $s+1$, so $W_{ns}\prec W_{(n+1)s}$. For $B(t,j)=[z^j]W_t$ the exact identity is

$$
n!\, B(ns,k)=a_{n,k}((n-k)!)^{s+1}.
$$

Indeed set $\ell=n-k$ and $F_h=\sum_{j=0}^k k^{\underline{j}} B((\ell+j)s+h,j)$. Each step from $h$ to $h+1$ for $0\le h<s$ multiplies $F_h$ by $\ell+k+1$: after reindexing, the two contributions have multipliers $\ell+j+1$ and $k-j$. At $\ell=0$ we have $F_0=1$, and increasing $\ell$ by one replaces $F_0$ by $F_s$, giving $F_0=((\ell+k)!/k!)^s$. On the array side, separating the full rows gives $\binom nk^{s+1}=\sum_{j=0}^k\binom nj a_{n-j,k-j}$. Multiply this identity by $(\ell!)^{s+1}k!$ and compare with $n!F_0$ in reverse order. All terms with $j>0$ match by induction on $n$, hence so does the first term. Applying $T_n$ a total of $s+1$ times therefore recovers $(n!)^s P_n$.

### An exact short recurrence at width four, cap two

For $N\ge2$, $1\le k\le N/2$, put $\ell=N-2k$ and $a_{N,k}=a^{(2,4)}_{N,k}$. The formal proof in `U24.recurrence` gives

$$
\begin{aligned}
 k((\ell-k)^2+5k^2)a_{N,k}
 &=Nk\ell\,a_{N-1,k}\\
 &\quad+18N(2\ell+1)(\ell+1)a_{N-1,k-1}\\
 &\quad+6N(N-1)(k-2\ell-1)a_{N-2,k-1}.
\end{aligned}
$$

There is no singular step at the top degree, even when $\ell=0$. The coefficient of the last term can have either sign.

To derive it, write $L_{h,j}$ for the mixed-margin count where $j$ columns have margin $k-1$ and the rest have margin $k$. For $1\le j\le4$ we have

$$
jk L_{h,j-1}=(j-1)(2h-4k+j)L_{h,j}+(2-j)hL_{h-1,j}+(4-j)hL_{h-1,j+1},
$$

omitting the last term at $j=4$. Indeed raise one of the $j$ smaller margins and mark one occupied cell in that column. Deleting the marked bit gives either an empty row or a singleton outside that column. Summing over the $j$ choices counts an empty row $j$ times, a singleton in a smaller column $j-1$ times and a singleton in a larger column $j$ times. The number of singleton rows plus twice the number of empty rows is $2h-4k+j$. Summing this slack identity over arrays and using row exchangeability gives the formula.

Let $B_h,C_h,D_h$ here denote $L_{h,1},L_{h,2},L_{h,3}$ respectively and set $n=N-1$. The slack identity for equal margins gives $2NB_n=\ell a_{N,k}-N a_{n,k}$; the $j=1$ identity then gives $6NC_n=(4k-N)a_{N,k}+N a_{n,k}$. Combining the $j=2,3$ identities at height $n$ eliminates $D_{n-1}$, yielding

$$
k^2 a_{N,k}=N\ell C_n+N(4\ell+2)D_n+Nn\,a_{n-1,k-1}.
$$

Now substitute $2k D_n=3(\ell+1)a_{n,k-1}-n a_{n-1,k-1}$ from the $j=4$ and equal-margin identities. This proves the recurrence.

For $0\le n\le80$ the Lean certificate generates the two rows from this recurrence, starting with $P_0=P_1=1$. It checks signed polynomial divisions rather than storing root brackets. Write $p$ for the new row and $q$ for the old, padding $p$ with a leading zero if degrees agree. With leading coefficients $u,v$ and $A,B$ respectively in descending order, each reduction checks the identity

$$
A^2 p + d r = (Au z + Av - Bu)q
$$

coefficient by coefficient, with $d>0$, $\deg r=\deg q-1$, and positive endpoints of $r$. The next pair is $q,r$ and the next scaling divisor is $A^2$; initially $d=1$. At every root of $q$ the signs of $p$ and $r$ are opposite. Induction back from a constant lower row thus supplies the strict alternating order by sign bracketing, with the last bracket at infinity only if the degree grows. The degree and simplicity checks account for all complex zeros. This finite verification uses no numerically estimated roots and no supplied table of polynomial coefficients.

### An upper-ray Turán test without phase counting

The additional Lean files give an **alternative** to the four-column argument. They do not use the imported saddle estimates. Put $x>0$ and write $V_j=P_j(-x)$. For $n\ge81$, at every zero $V_n=0$ in the range $x=4u^4$, $u\ge15/4$, `U24.upper` proves

$$
V_{n-1}V_{n+1}<V_n^2.
$$

This covers the whole upper range $t\ge38/7$ above, since $t=\sqrt2 u$. This does not require the other zeros to be real. To prove full interlacing it suffices to check this inequality at the remaining zeros: by induction, $V_{n-1}$ has alternating nonzero signs at the zeros of $V_n$, so $V_{n+1}$ has the opposite signs there. The base is the finite verification through 80 above. See `U24.reduce_to_turan` and `U24.reduce_radial`.

**Excluding the extremes.** For $n\ge13$, every such positive $x$ with $V_n=0$ satisfies $1<n^4 x$ and $x<n^4$. For the inner estimate use $a_{n,1}=n^4-4n^2+3n$, from the recurrence. For the outer one use $3a_{n,m-1}\le2n^4a_{n,m}$, $m=\lfloor n/2\rfloor$. Monotone ratios give strict alternating-sum signs outside this range.

Here is the outer coefficient estimate. Compressing a gap of two between two column margins cannot decrease the count. Indeed, for $v_0+1=v_1$, the raising identities give

$$
v_1 C_n(v+e_0)-(v_1+1)C_n(v+e_1)
=n(C_{n-1}(v-e_1)-C_{n-1}(v-e_0)).
$$

The assertion follows by induction (negative margins are impossible). At margin $(k-1,k,k,k)$ this bounds the term with first margin reduced again by the count with a different margin reduced. The slack identity therefore gives $(2h-4k+1)L_{h,1}\le2k a_{h,k}$. Substituting in the equal-margin identity, with $l=N-2k$, yields

$$
l(2l-1)a_{N,k}\le N(2N-1)a_{N-1,k}.
$$

Apply twice with $k=m-1$ and $N=n,n-1$. The product on the left is at least six. Meanwhile $a_{n,m}\ge a_{n-2,m-1}$ follows just from the last term of the three-height recurrence since $m\ge6$ and $n-2m\in\{0,1\}$.

**Exact finite moments.** Write $r=(1+i)u$, $S=1+4r+6r^2$. Average the row symbol $R$ over triples of independent roots of unity $X,Y,Z$ of order dividing any $N>2(n+1)$, substituting for its variables

$$
rXYZ,\quad rX/(YZ),\quad rY/(XZ),\quad rZ/(XY).
$$

For each of the three heights $j=n-1,n,n+1$, the average of $R^j$ is exactly $V_j$: expansion gives a term per matrix, and the three geometric sums select precisely equal margins. No nonzero frequency can alias. Pair the samples for $r,-r$, conjugating both values when $E=\Re(X^2+Y^2+Z^2)/3$ is negative. Their real moments are unchanged. Divide the resulting pair by $S$ and write $M_j$ for the sum over the mesh of both normalized $j$-th powers. Thus $\Re(S^jM_j)=2N^3V_j$. At $V_n=0$, $S^n M_n$ is purely imaginary. It suffices that

$$
\frac{101}{100} |M_{n\pm1}-M_n|<|M_n|,
$$

since $|S|\le(101/100)\Im S$ and the real parts after multiplication and division by $S$ then have opposite strict signs.

**Concentration by angle halving.** Write $e=|E|$, $B=(1+e)/2$. For any even $m\le n$,

$$
\sum B^m\le8\sum e^m.
$$

In fact $B$ is the mean square of the three real parts when $E\ge0$ and of the three imaginary parts otherwise. It is at most the corresponding mean of absolute values. That mean is the absolute value of a signed mean, giving four sign choices up to simultaneous reversal and two choices of projection. The even moments of each of these eight signed means equal the moment of $E$, by the same geometric sums applied to powers of single projections. This is `U24.eighth`.

With $a=1/(3u)\le4/45$, the normalized values can be ordered as $z,w$ with

$$
|z-e|\le a(1-e),\qquad |w|\le(1-8a/5)(e+7a(1-e)/6),\qquad |w-1|\le1-e+3a .
$$

Indeed before dividing by $S$ the values are $1\pm4r(c-ih)+6r^2e$, where $c$ is the absolute product of the selected projections and $h$ up to sign is the product of the complementary projections. For three numbers of modulus at most one, the absolute product is at most the mean square and at least one minus the sum of the three deficits from squared modulus one. Thus $|c-e|\le(1-e)/2$ and $|h|\le(1-e)/2$. The secondary value at $e=c=1,h=0$ has modulus at most $(1-8a/5)|S|$. See `U24.corners` and `U24.modes`.

Take $m$ the greatest even integer at most $n$, hence $m\ge80$. Divide all sums below by $A=\sum e^m>0$. Put $F=e+(21/200)(1-e)$ and $k=1+11/(5m)$. Since $F=(79/100)e+(21/100)k(B/k)$, a convex secant gives

$$
\frac{\sum F^m}{A}\le (79/100+21k/100)^m\le 8/5
$$

using $k^m\ge8$ and the eight-choice comparison above. Moreover

$$
(1-e)F^{m-1}\le\frac{27}{2000}B^m .
$$

Indeed $20(B-F)F^{19}\le B^{20}-F^{20}$. Multiply by $F^{60}$ and use $s^3(1-s)\le27/256$ on $[0,1]$ at $s=(F/B)^{20}$, then $F^{m-80}\le B^{m-80}$.

Write $D=(1-8a/5)^{n-1}$. A secant from $e$ to $F$ bounds the increase from $e^m$ to $(e+p(1-e))^m$ by $10p(F^m-e^m)$ for $p=a,7a/6$. This controls $|z^m-e^m|$ by the binomial theorem and bounds $|w|^n$ after factoring out $D$. For $j=n-1,n$ bound each first difference by $|z|^j|z-1|$ or $|w|^j|w-1|$, using the preceding weighted estimate and $F^{m-1}\le F^m+(1-e)F^{m-1}$. The first difference for $z$ also accounts for the shift from $m$ to $n$ when odd. Summing yields

$$
\begin{aligned}
\Re M_n/A &\ge 1-D-(6+7D)a-0.1188,\\
|M_{n\pm1}-M_n|/A &\le 0.1188+D(0.108+5.25a).
\end{aligned}
$$

The outer bound gives $na>9/20$. Bernoulli's inequality yields $D\le 1/(1+(8/5)(n-1)a)$. Therefore $D(28/25+13a)+6a<3/4$: use $D\le59/100$ for $a\le11/2000$; thereafter use $D\le1/(1+128a)$ and check the endpoints after clearing the denominator. This proves both disk inequalities. The decimal constants here denote exact rationals.

### Uniform lower-ray cells

For the same alternative proof, `U24.Low.lower` proves the strict Turán test at every middle-row zero $x=t^4$, $t>0$, $n\ge81$ with

$$
t(16n-127)<165.
$$

This is an interval verification rather than a list of roots. With $V_j=P_j(-x)$ put $D_-=V_n-V_{n-1}$ and $D_+=V_{n+1}-V_n$. It suffices to know either a strict sign for $V_n$ (no zero) or a common strict sign for $D_-,D_+$ (negative product $V_{n-1}V_{n+1}$ at a zero).

Each cell below is $L\le t(16n-s)<U$. The signs are for the indicated functions on the **whole** cell, for all integers $n\ge81$. The cells overlap, and $nt>1$ at every zero by the inner bound.

| $L$ | $U$ | $s$ | Last quota $M$ | Verified sign |
|---:|---:|---:|---:|:---|
| 15 | 26 | 14 | 6 | both differences negative |
| 25 | 32 | 20 | 6 | middle negative |
| 31 | 42 | 26 | 9 | both differences positive |
| 41 | 50 | 32 | 9 | middle positive |
| 49 | 60 | 39 | 10 | both differences negative |
| 59 | 68 | 45 | 12 | middle negative |
| 67 | 78 | 51 | 13 | both differences positive |
| 77 | 86 | 56 | 17 | middle positive |
| 85 | 96 | 59 | 18 | both differences negative |
| 95 | 104 | 67 | 18 | middle negative |
| 103 | 114 | 75 | 21 | both differences positive |
| 113 | 122 | 84 | 21 | middle positive |
| 121 | 132 | 93 | 22 | both differences negative |
| 130 | 139 | 106 | 24 | middle negative |
| 138 | 149 | 109 | 25 | both differences positive |
| 147 | 156 | 119 | 27 | middle positive |
| 154 | 165 | 127 | 28 | both differences negative |

Here is how the Lean certificates work. Write $b_k$ for the coefficients of the tested polynomial before evaluation at $-x$. Each sequence is nonnegative. From (2) and the quota-one formula, $(k+1)^4a_{j,k+1}\le j^4a_{j,k}$. For a difference use the occupied-last-row bounds from Section 5 as well, obtaining in all three cases

$$
k(k+1)^3 b_{k+1}\le4(n+1)^4 b_k .
$$

The check $4(82U)^4\le M(M+1)^3(16\cdot81-s)^4$ suffices for decreasing magnitudes beyond $M$, since $(n+1)/(16n-s)$ decreases. The chosen truncation has last sign opposite the desired sign $\epsilon$, so it suffices to prove a strict sign for the partial sum.

Set $d=16n-s$ and $xd^4=(L^4+U^4z)/(1+z)$ for $z\ge0$. Check coefficientwise positivity in $z$ of

$$
\epsilon\sum_{k=0}^M b_k (-L^4-U^4z)^k\big(d^4(1+z)\big)^{M-k}.
$$

More precisely, for each coefficient in $z$ the forward differences in $n$ at 81 are nonnegative through order $4M$; the constant coefficient at 81 is strictly positive. Each $b_k$ has height degree at most $4k$ by removal of one row: taking a difference cancels the empty-row term and every other term lowers the total margin. Consequently the cleared expression has degree at most $4M$ in height, and the difference check proves strict positivity at every $z\ge0$ and every required height. In the formalization the sample index is $n-1$, starting at 80. The lists of integer coefficients are generated by the short recurrence, not supplied.

**Keeping the kernel calculation small.** The coefficients are checked by integer evaluation at a power $B=2^{24+60M}$. This is an exact encoding, not modular evidence. At each sampled height the checker also evaluates the recurrence for the absolute majorant (all positive terms, $z=1$), bounding the sum of absolute coefficients by a number $H$. It requires $2^{4M+1}H<B$ at each sample. Each subtraction level can at most double the maximum such bound. Hence each coefficient $v$ in every tested polynomial satisfies $2|v|<B$. For an integer $v+Bq$ the residue in $[0,B)$ is below $B/2$ precisely when $v\ge0$; then the residue is $v$ and Euclidean division returns $q$. Repeating through all $M+1$ coefficients decides their signs. `U24.Low.packed_ok` proves that acceptance implies the original coefficientwise test.

Taken together, the reductions and certificates leave the following **middle region** for this alternative argument (`U24.Low.reduce_middle`):

$$
n\ge81,\qquad \frac{165}{16n-127}\le t<\frac{15\sqrt2}{4},\qquad P_n(-t^4)=0 .
$$

### The middle region by an integrated disk test

Here is how the Lean proof closes the remaining region. It uses no saddle asymptotics. We explain the bounds since the method can work even when a phase count is inconvenient. All decimals below stand for exact rationals.

Write $u=t/\sqrt2$, $r_0=(1+i)u$, $S=1+4r_0+6r_0^2$, and define

$$
\begin{aligned}
J&=1+8u+28u^2+48u^3,& D&=|S|^2,\\
p&=2uJ/D,& L&=np,\\
\kappa&=(1+4u+4u^2)/J,& \sigma&=\Im S/|S|.
\end{aligned}
$$

Then $0<p<2/3$, $0\le\kappa\le1$, $L\ge14.5$, and

$$
40(1/4+8u(4/9)+28u^2(7/12)+48u^3(2/3))\le LJ.
$$

These polynomial bounds after clearing denominators use $nu\ge7.28+7.9u$ through $u=1/10$ and $n\ge81$ thereafter.

Use the cube $[-\pi/2,\pi/2)^3$, with angles $\theta_1,\theta_2,\theta_3$. Write $q=\sum\theta_i^2$, $Q=\sum\sin^2\theta_i$, $P=\sum_{i<j}\sin^2\theta_i\sin^2\theta_j$, $C=\prod\cos\theta_i$, $H=\prod\sin\theta_i$, $E=1-2Q/3$. Use weight $1$ on $Q<3/2$, $1/2$ on equality, zero elsewhere. Its mass is $\pi^3/2$. Integrate the four normalized powers $f^j$, summed over independent signs on $C,H$, where

$$
f(C,H)=\frac{1+4r_0(C-iH)+6r_0^2E}{S}.
$$

Denote this integral by $M_j$. Then $\Re(S^j M_j)=2\pi^3V_j$. Indeed, on the full cube the sum of the four unnormalized powers is $\pi$-periodic in every angle. Its real part is unchanged by adding $\pi/2$ to all angles: $Q$ becomes $3-Q$, and up to signs the products swap and the symbols conjugate. This accounts for the half mass. To compute the full integral, average the finite quadrature above over translates. Translation multiplies each nonconstant Fourier term by a constant and leaves the extracted terms unchanged. The four terms correspond to the rays $\pm r_0$ and the angles $\pm\theta$. Thus their real parts together have mean $4V_j$.

Set $\alpha=1.22\kappa$. For fixed sign of $C$, define the score by averaging over the two signs of $H$:

$$
g(C)=\operatorname{avg}_{\pm H}
\left[\Re(e^{i\alpha} f^n)-|f-1|\,|f|^{n-1}/\sigma\right].
$$

We show that $|f|\le1$ on the sector and the weighted integral of $g(C)+g(-C)$ is positive. Consequently $|M_{j+1}-M_j|<\sigma|M_n|$ for $j=n-1,n$. Apply the disk test above to the unnormalized moments: at $V_n=0$ this proves $V_{n-1}V_{n+1}<0$.

**Damping.** By $C^2+H^2=1-Q+P$, the quantity $d=(1-|f|^2)/(2p)$ is a weighted mean with weights $1,8u,28u^2,48u^3$ of

$$
2(1-C-H),\qquad Q-P,\qquad (6/7)(1-E(C-H)),\qquad Q(1-Q/3).
$$

The second entry is at least the last. For $d\ge0$ use $|f|^{n-1}\le\exp(-79Ld/80)$. We measure integrals in units $V=4\pi/(3L^{3/2})$.

**Central ball.** Put $r=\sqrt{Lq}$ and $v=27(\theta_1\theta_2\theta_3)^2/q^3$, with $v=0$ at the origin. On $r\le4.6$ we have $q\le1.46$. Write $d=d_0\pm\sqrt v\,\delta$ using the displayed weighted mean (keeping $P$ fixed). Then

$$
d_0\ge q(1-r^2/40),\qquad d_0-|\delta|\ge q(1-.122r-.0075r^2).
$$

For the first bound, the entries without the linear term in $H$ are bounded below by $q(1-bq)$ for $b=1/4,4/9,7/12,2/3$ respectively. Use $C\le e^{-q/2}$, $Q\ge q-\sum\theta_i^4/3$ and $P\le\sum_{i<j}\theta_i^2\theta_j^2$. For the second, $|H|\le.1925\sqrt v\,q^{3/2}(1-q/10)$ follows by halving each angle and using the cosine bound. With $x=\sqrt q$ and $A=(1-q/6)^2$, lower bounds on the four entries divided by $q$ at either extrapolated sign are

$$
\begin{aligned}
&1-q/4+q^2/32-.385x(1-q/10),\\
&A(1-qA/3),\\
&(6/7)((1-q/4-.385x)(1-2q/3)/2+2A/3),\\
&A(1-qA/3).
\end{aligned}
$$

Each dominates $1-.122(3.8x)-.0075(14.5q)$ by polynomial inequalities. The origin follows directly. The average of the two exponential upper bounds involves $\cosh(\sqrt v\,z)$; use $\cosh(\sqrt v\,z)-1\le v(\cosh z-1)\le v e^{|z|}/2$ by convexity of $\sinh$ on the positive half-line and the double-angle formula.

Subdivide $0\le r<4.6$ into 920 intervals $[a,b)$ of length $1/200$. On such an interval put

$$
\begin{aligned}
B&=\exp(-(79/80)(1-b^2/40)a^2),\\
W&=B+(v/2)\exp(-(79/80)(1-.122b-.0075b^2)a^2),\\
F&=.049b^2(1+.102b).
\end{aligned}
$$

Thus $\operatorname{avg}|f|^{n-1}\le W$ and $|f-1|/\sigma\le F$ (use $1-C\le q/2$, $Q\le q$ and the product bound). For $a\ge1.9$ take $g(C)\ge-(1+F)W$.

For $b\le1.9$, set $z=f(C,0)$ and $y=r^2$. Now $\Re z\ge1-y/n\ge.955$ and $e^{-1.025b^2}\le |z|^n\le B$. To see the phase bound, the identity

$$
-\Im z/p=\frac{(1-12u^2)\,2(1-C)+(4u+16u^2)Q}{J}
$$

gives $0\le -n\Im z$, $\kappa y-y^2/43\le -n\Im z\le\kappa y+(1-\kappa)y^2/280$ using $5(12u^2-1)\le J(1-\kappa)$. Hence $|\alpha+n\arg z|\le w=\max(1.22-.90a^2,1.05b^2-1.22)$ by bounding $-\arg z$ between $-\Im z$ and $-\Im z/.955$. The half-angle formula gives $\cos(\alpha+n\arg z)\ge A_0=2(1-w^2/8)^2-1$.

The perturbations $f-z$ are opposite, with $n|f-z|\le.145b^3\sqrt v$. The even binomial terms give $|\operatorname{avg} f^n-z^n|\le |z|^n(\cosh(n|f-z|/|z|)-1)\le .016vb^6 B$. Altogether the lower bound here is

$$
\max(A_0,0)e^{-1.025b^2}-\max(-A_0,0)B-.016vb^6B-FW.
$$

Both lower bounds are affine in $v$, whose angular mean is $9/35$. In fact, for $T=(22(\theta_1\theta_2\theta_3)^2-(2/3)\sum_i\theta_i^6)/q^3$ the sum of the three differences $T(R\theta)-T(\theta)$ is $1-35v/9$ away from zero. Use the three coordinate-plane reflections taking $(x,y)$ to $((x+y)/\sqrt2,(x-y)/\sqrt2)$. These preserve shell integrals and $T$ is bounded. Multiply the resulting bounds by $b^3-a^3$ and sum. The exact lower sum exceeds $.19$ by directed integer rounding: exponential bounds use $(1-t/1024)^{1024}\le e^{-t}\le(1+t/1024)^{-1024}$ on the required range. Thus the central ball contributes more than $.19V$.

**Tails.** On the entire sector the distance $|f-1|/\sigma$ is at most $1.5$ for the principal sign and $3$ for the secondary sign, by the triangle inequality and $|H|\le Q/4\le3/8$.

* On the secondary sign replace $C$ by $-C$ in the damping formula. Lower bounds for the first and third entries are $\max(4-2.5Q,1.25)$ and $(6/7)\max(2-2Q,.875)$ using $C\ge1-Q$. For both other entries take $Q(1-Q/3)$. This is piecewise concave, so only $0,9/16,1.1,1.5$ need checking. They give $d\ge.8,.5,.228$ on $u\le.2$, $.2\le u\le1$, $1\le u\le15/4$ respectively. In the second range $L\ge27$, in the last $p\ge.6$ and $|f|^2\le.7264$. Thus $L^{3/2}|f|^{n-1}\le.0012$ and $g(-C)\ge-.005/L^{3/2}$.
* For $q\ge1.46$ we have $C\le.482$, $Q\ge.83$, and $C+|H|\le.725$ by $|H|^2\le(Q/3)^3$, $C^2\le(1-Q/3)^3$, splitting at $Q=1.14$. Thus $d\ge.55$, improved to $.68$ for $H\le0$ and $u\le.2$. The exponential bounds give $g(C)\ge-.031/L^{3/2}$ after averaging.
* For $q\le1.46$, $C+|H|\le1-3q/16$ by the same product bounds and $C\le 1-.354q$, splitting also at $Q=.78q$. Using $Q\ge q(1-q/6)^2$ gives $d\ge3q/8$, so $g(C)\ge-2.5e^{-.37r^2}$. Beyond $r=4.6$ sum over annuli with successive radii $R_m=4.6(1.05)^m$: $R_m^3e^{-.37R_m^2}\le.04(.55)^m$. The volume differences give a loss at most $.04V$.

The two uniform losses together are at most $.036\pi^3/(2L^{3/2})<.15V$, so the margin is strictly positive, as needed.
