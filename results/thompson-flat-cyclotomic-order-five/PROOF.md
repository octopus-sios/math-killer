# A density-one region for non-flat quinary cyclotomics

[Sam Elder, *Flat Cyclotomic Polynomials: A New Approach*, §10, Conjecture 8](https://arxiv.org/pdf/1207.5811#page=48) asks whether every cyclotomic polynomial of order five is non-flat. His Theorem 50 excludes a family with three nested congruences. Here is a different sufficient condition: a single integer witness checked by modular arithmetic. It excludes a set of relative density one. In fact the height bound it certifies grows with the **third** prime. The test is complementary to Theorem 50: for $t\equiv\pm1\pmod{pqrs}$ it never succeeds at height one.

The issue here is density **within** a fixed order. Exceptional sets of natural density zero among all integers could still contain the entire family under consideration. For background see [Lola Thompson, *Cyclotomic statistics*, §§2, 3 and 5](https://www.lolathompson.com/uploads/1/1/0/6/110629329/cyclotomic_survey_final.pdf), and [the discussion of order at least four in Bachman](https://arxiv.org/pdf/2602.07727#page=3). The use of unit-circle evaluations for lower bounds on height is classical; see e.g. [Bzdęga, §2, Lemma 3](https://arxiv.org/pdf/1407.3359#page=3). His Theorem 1 constructs examples of large height with prescribed growth conditions on successive primes, and [Bzdęga, Lemmas 8–9](https://arxiv.org/pdf/1407.3359#page=5) already imply bare linear height growth $A(pqrst)\gg_{p,q} r$ and unboundedness for every fixed odd pair $p<q$, including $(3,5)$, via Dirichlet's theorem. We therefore claim **no novelty** for bare unboundedness or linear height order; our contribution is the explicit finite modular criterion (1), explicit unit-class congruence families (formalized in Lean 4), and the paper-only **count** of exceptions $O_\epsilon(x\log\log x/\log x)$ across odd squarefree five-prime products via simultaneous control of the factors in a unit-circle evaluation.

Write $A(n)$ for the greatest absolute coefficient of $\Phi_n$, and take
$2<p<q<r<s<t$ prime, $n=pqrst$.

**Theorem.** Fix $0<\epsilon\le1$. As $x\to\infty$,

$$
\#\{n\le x:A(n)\le(\log r)^{2-\epsilon}\}
\ll_\epsilon \frac{x}{\log x}\log\log x,
$$

where only products as above are counted. In particular this bounds the number of flat ones. The total number of these products is of order $x(\log\log x)^4/\log x$. Thus the exceptional proportion is $O((\log\log x)^{-3})$. The theorem does **not** decide Elder's conjecture.

## The finite test

Put $m=pqrs$. For $U\mid m$ write $d_U(b)=\|b/U\|$, with $\|\cdot\|$ distance to the nearest integer. Let $O(b)$ and $E(b)$ be the products of $d_U(b)$ over divisors with an odd and a **positive even** number of prime factors, respectively. For any nonnegative integers $b,H$,

$$
O(b) E(bt)>2^{15} m H E(b) O(bt)
\quad\Longrightarrow\quad A(mt)>H. \tag{1}
$$

In fact our exceptional count bounds the number for which **no** $b$ passes (1) with $H=\lfloor(\log r)^{2-\epsilon}\rfloor$. There is no spacing assumption in (1). The test only sees $t$ modulo $m$. In Lean, (1) is theorem `Quinary.quinary` in [ThompsonFlatCyclotomicOrderFive.lean](../../lean/Conjectures/ThompsonFlatCyclotomicOrderFive.lean): each $d_U(b)$ is scaled by $m$ by taking the least absolute residue of $b(m/U)$ modulo $m$. The common factor $m^{15}$ cancels. The same Lean file proves that every passing unit class gives arbitrarily large prime extensions (`Quinary.progression`, by Dirichlet), including the example below (`Quinary.example_class` for all primes in it and `Quinary.example_family` for infinitude). The distribution and counting arguments below are paper proofs, not part of the Lean verification.

The exception estimate is sharp in order of magnitude **for this test**, as shown at the end. No lower bound on the number of flat polynomials is implied.

**Proof of (1).** Let $B(X),C(X)$ use the same odd and even products as $O,E$, respectively, with factors $X^{m/U}-1$. By Möbius inversion,

$$
\Phi_m(X)B(X)=(X^m-1)C(X).
$$

Apply this also at $X^t$, use $\Phi_m(X^t)=\Phi_m(X)\Phi_{mt}(X)$ and cancel $X^m-1$ before specializing. At $z=\exp(2\pi i b/m)$ one gets

$$
\Phi_{mt}(z)B(z^t) C(z)=t C(z^t)B(z).
$$

Here the factor $t$ comes from the geometric sum with ratio $z^m=1$. The leftmost factor has modulus at most $mt A(mt)$ since $\deg\Phi_{mt}<mt$. Each chord lies between $4d_U$ and $8d_U$, by concavity of sine on $[0,\pi/2]$ and $\pi<4$. This proves (1), even without dividing by any chord. The same proof for $m$ a product of two primes gives (1) with $2^3$ instead of $2^{15}$.

**Example.** Take $(p,q,r,s)=(131,139,191,257)$ and $t>257$ prime with

$$
t\equiv636512754\pmod{893825183}.
$$

With $b=65$, the residues of $bt$ at these four primes are $(1,-1,2,-2)$. Here $O(b)/E(b)=65$, since $b<p/2$ and the products of the divisors in the two lists agree. Direct substitution gives

$$
2^{15}m\,O(bt)/E(bt)<65.
$$

This certifies $A(mt)>1$ throughout the class. The calculation is both included in the Lean proof and independently checkable by running [verify.py](verify.py) with Python 3 (it also checks that changing the class by one breaks this certificate).

## Linear growth with the first two primes fixed

As a deterministic application of (1), fix **any** two odd primes $p<q$ and put $M=pq$. Take $r>q$, $s>r$, $t>s$ prime with

$$
r\equiv-1\pmod M,\qquad s\equiv2\pmod{Mr},\qquad bt\equiv a\pmod{Mrs},
$$

where

$$
a=\tfrac{r-1}{2}s+3,\qquad b=rs+\tfrac{s+1}{2}.
$$

Then $A(Mrst)\gg_{p,q}r$. In particular the linear dependence on $r$ in the classical upper bound $p^7 q^3 r$ [of Bateman, Pomerance and Vaughan, recalled by Bzdęga](https://arxiv.org/pdf/1407.3359#page=1) is needed even with these two primes fixed. These classes always give arbitrarily large prime choices at each stage, by Dirichlet's theorem: $a\equiv1$ and $2b\equiv-1$ modulo $M$, $a\equiv2$ and $2b\equiv3$ modulo $r$, and $a\equiv3$ and $2b\equiv1$ modulo $s$.

For the proof use $\Delta_d(x)$, distance to $d\mathbb Z$, in place of $\|x/d\|$ in both products; write the resulting products as $O',E'$. The scaling cancels from (1). We have

$$
O'(a)\le6M^3 r^3s^3,\quad E'(b)\le M^4 r^3s^4,\qquad
E'(a), O'(b)\ \ge r^4s^4/256.
$$

Indeed:

* For $O'(a)$ the four singleton distances are $1,1,2,3$; bound the other distances by their moduli. For $E'(b)$ use $\Delta_{rs}(b)\le s$, bounding the rest by their moduli.
* For $E'(a)$, we have $a\equiv r+2\pmod{Mr}$ and $a\equiv3-s\pmod{Ms}$. Thus the distances at $pr,qr$ are at least $r$, and at $ps,qs$ at least $s/4$. The distances at $rs$ and $Mrs$ are both $a\ge rs/4$. Finally $\Delta_M(a)=1$.
* For $O'(b)$, the distances at $p,q$ are at least one. At $r,s$ they are $(r-3)/2,(s-1)/2$, hence at least $r/4,s/4$ respectively, and the same lower bounds hold at $Mr,Ms$. At $prs,qrs$ they are at least $rs$ since $rs<b<3rs/2$.

Thus (1) passes whenever $2^{15}\cdot 6\cdot 256^2 M^8 H < r$. For $M=15$ this includes $10^{20}H<r$. The Lean theorems `Quinary.linear_family` and `Quinary.unbounded` verify the case $(p,q)=(3,5)$: for every prime $r\equiv29\pmod{30}$ satisfying the latter inequality, arbitrarily large $s$ in the stated class admit arbitrarily large prime extensions $t$ with height greater than $H$. In particular these heights are unbounded.

## How to get witnesses in the density theorem

We want $O(bt)$ small enough to pay for $m$ in (1). To do so prescribe small residues of $a=bt$ at all four primes. Varying the last two residues gives many tries to make $E(b)$ small too, by hitting a narrow strip on a two-dimensional torus. The other factors must not erase the gain. We first work with a uniform unit instead of a prime $t$; a sieve with Kloosterman sums will transfer the estimates to primes.

We give details for a dyadic box, writing $r\in[R,2R)$, $s\in[S,2S)$ and likewise with capitals for other primes. Implied constants may depend on $\epsilon$. Write $\kappa=\epsilon/20$. Take $R$ large and set

$$
L=\log R,\quad \tau=L^{-\kappa/4},\quad K=\lfloor L^{\kappa}\rfloor,\quad
\delta=1/(10K),\qquad I=[R^{\tau/100},R^{\tau/50}]\cap\mathbb Z.
$$

Choose a coprime pair $u,v\in I$, and specify $a$ modulo $m$ by residues $(1,2,u,v)$ at $(p,q,r,s)$. We will want

$$
d_{pq}(a)\ge L^{-2\kappa},\qquad
d_U(a)\ge\delta\quad(U=pr,qr,ps,qs,rs,m). \tag{2}
$$

Call such pairs good. First suppose the good pairs have harmonic weight

$$
\sum_{\rm good}1/(uv)\gg (\tau L)^2. \tag{3}
$$

**Random last residue.** For a uniform unit $t\bmod m$, put $b=a/t\bmod m$ for each pair. Seek

$$
d_{rs}(b)<\eta_{uv}:=1/(uv L^{2-2\kappa}).
$$

We must keep $d_{jrs}(b)$ away from zero even for small $j$. Let $w$ be the product of those of $p,q$ at most $K$ (empty product $1$). Condition temporarily on $t\bmod w$. By the Chinese remainder theorem,

$$
b/(wrs)\equiv c+u X+v Y\pmod 1,
$$

where $c$ is fixed, $X=((swt)^{-1}\bmod r)/r$ and $Y=((rwt)^{-1}\bmod s)/s$ are independent uniform nonzero grid points. Call a pair a hit if $b/(wrs)$ is at distance less than $\eta_{uv}/w$ modulo one from some $k/w$ with $(k,w)=1$. This gives the desired bound at $rs$ and ensures $d_{jrs}(b)\ge (1-\eta_{uv})/j>\delta$ for $j\mid w$ prime.

In the continuous unit square each hit has probability $2\eta_{uv}\varphi(w)/w$, and different hits are pairwise independent: the two primitive positive vectors are nonproportional, so their integer matrix induces a surjective endomorphism of the two-torus preserving normalized Haar measure. For the grid the probabilities of hits and pair intersections differ from their continuous values by $O(wR^{-49/50})$. Indeed, rounding each coordinate down changes either linear form by $O(R^{-49/50})$ since $u,v\le R^{1/50}$. Each continuous form is uniform, so proximity to one of the $O(w)$ strip boundaries costs $O(w R^{-49/50})$, and deleting zero rows and columns costs $O(1/R)$. Put

$$
\nu=\frac{2\varphi(w)}{w}\sum_{\rm good}\eta_{uv}\asymp L^{3\kappa/2},
$$

using (3), $\varphi(w)/w\gg1$ and the matching trivial upper bound. For the hit count $D$ among good pairs we have $\mathbb E[(D-\nu)^2]\ll\nu$, uniformly under the conditioning. Indeed the continuous variance is at most $\nu$ by pairwise independence and the total grid error in the second moment about $\nu$ is $o(1)$: there are at most $R^{(2/25)\tau}$ ordered pairs of strips and $w\le K^2$. This estimate thus holds without conditioning as well.

Unconditionally, for each good pair, the probability of a hit spoiled by $d_U(b)<\delta$ at a given divisor with an odd number of prime factors is $O(\delta\eta_{uv})$:

* If $U$ misses $r$ or $s$, condition on all coordinates but one it misses among these two. Since $\eta_{uv}\gg R^{-1/2}$, the remaining coordinate gives probability $O(\eta_{uv})$ for $d_{rs}(b)<\eta_{uv}$ by counting grid points (its multiplier is a unit). Unconditionally $b$ is uniform among units modulo $U$, so $d_U(b)<\delta$ has probability $O(\delta)$, since the zero residue is excluded and $U/\varphi(U)$ is bounded.
* Otherwise $U=jrs$ with $j=p$ or $q$. For $j\mid w$ spoiling is impossible. For $j>K$, fix the residue modulo $rs$. Then $b/U$ modulo one is uniform on a translated grid of step $1/j$ apart from one excluded value. The fraction within $\delta$ of zero is $O(\delta+1/j)=O(\delta)$, and $d_{rs}(b)<\eta_{uv}$ has probability $O(\eta_{uv})$.

Summing over pairs and all eight possible spoilers, the expected number of hit–spoiler incidences is $O(\delta\nu)$. Bounding the probability that $D<\nu/2$ by $O(1/\nu)$ and that there are at least $\nu/2$ such incidences by $O(\delta)$, we see that except on a fraction $O(1/K)$ of units there is an unspoiled hit. For it,

$$
O(b)\ge\delta^8,\quad E(a)\ge L^{-2\kappa}\delta^6,\quad
E(b)\le\eta_{uv},\quad O(a)\le 2uv/m.
$$

Thus (1) succeeds even for $H=\lfloor(\log r)^{2-\epsilon}\rfloor$, since $2-2\kappa-2\kappa-14\kappa=2-18\kappa>2-\epsilon$.

## Which first four primes work?

Count dyadic boxes on the scale $N(Z)=Z/\log Z$ for each prime in $[Z,2Z)$. We use the [Brun–Titchmarsh inequality, Lemma 10.1](https://math.dartmouth.edu/~carlp/aks0328.pdf#page=30) in just this form: if $M\le Z^{1/2}$ and a fraction $\rho$ of the units modulo $M$ are marked, the number of primes in the box in marked classes is $O(\rho N(Z))$.

We show (3) fails for at most

$$
O\big(N(P)N(Q)N(R)N(S)/K\big) \tag{4}
$$

ordered quadruples in the box (always imposing $p<q<r<s$). In fact after checking the first inequality of (2) we can hold $p,q$ fixed.

**First pair.** Since $a\equiv 1,2$ at $p,q$, we have
$a/(pq)\equiv 2/(pq)- (q^{-1}\bmod p)/p$ modulo one. If $d_{pq}(a)<L^{-2\kappa}$, the distance of the inverse fraction to zero is $O(L^{-2\kappa})$: it is at least $1/p$, and $2/(pq)\le 2/(5p)$. This marks $O(pL^{-2\kappa})$ classes of $q$. If $\log Q\le L^{\kappa}$, count all integers in each class at cost $O(Q/p)$ since $q>p$, losing only a factor $\log Q$. If $\log Q>L^{\kappa}$, use (6) below with modulus $p$, scale $Q$ and parameter $1/2$ in place of $\tau$ (indeed $p<2Q\le Q^{3/2}$ here). Take the indicator of the marked **inverse** fractions, two end intervals with Fourier absolute sum $O(\log(2p))$. The error $O(Q^{17/20}\log^2(2Q))$ is then negligible compared to $N(Q)/K$. Either way, for fixed $p$ there are $O(N(Q)/K)$ exceptions.

**The other even divisors.** Write $U=Mi$ with largest prime $i=r$ or $s$, so $M$ is one of $p,q,r,pqr$. Varying the coordinate $z=u$ or $v$ at $i$, and fixing the other coordinates, $a/U$ modulo one is a constant plus $z\alpha$ with

$$
\alpha=(M^{-1}\bmod i)/i.
$$

If $M\le K$ it is $p$ or $q$. Insist that both $u,v$ avoid $1\bmod p$ and $2\bmod q$. Then
$a/U\equiv z/(Mi)+(a-z)i^{-1}/M$ modulo one (inverse modulo $M$), giving $d_U(a)\ge (1-z/i)/M>\delta$.

If $M>K$, exclude primes $i$ for which

$$
\|h\alpha\|<R^{-\tau/200}\quad\text{for some }1\le h\le K. \tag{5}
$$

For fixed preceding primes this costs $O(N(Z)/K)$ in the box $Z=R$ or $S$:

* For $Z\le R^{10}$, (5) gives $i\mid M k-h$ for $|k|\le 2Z R^{-\tau/200}$. Each such integer $M k-h$ is nonzero and of size $O(Z^4)$, so has $O(1)$ prime factors at least $Z$. Summing over $h,k$ gives the claim.
* For $Z>R^{10}$, $M\le (2R)^3\le\sqrt Z$. By the identity $\alpha\equiv 1/(Mi)-(i^{-1}\bmod M)/M$ modulo one, (5) forces $\|h(i^{-1}\bmod M)/M\|\le 2R^{-\tau/200}$. This fraction is nonintegral since $h<M$. Among units modulo $M$ this condition costs a fraction $O(R^{-\tau/200})$: multiplication by $h$ on all residues gives the multiples of $(h,M)$ with equal multiplicity, zero is not counted, and $M/\varphi(M)$ is bounded. Apply Brun–Titchmarsh and sum over $h$.

Outside (5), on each dyadic interval $[D,2D)\cap\mathbb Z\subset I$ only $O(D/K)$ values of $z$ violate $d_U(a)\ge\delta$, uniformly in the translate. Indeed, for $\|y\|\le\delta$ the squared modulus of
$\sum_{j=0}^{K-1}\exp(2\pi i j y)$ is $\gg K^2$ by taking real parts. Summing this square at $y=z\alpha+\text{constant}$ costs $KD+O(K^2 R^{\tau/200})$ by geometric summation using (5)'s exclusion. Here $K R^{\tau/200}=o(D)$ since $D\ge R^{\tau/100}$ and $\tau L=L^{1-\kappa/4}$.

**Supply of primitive pairs.** On each full dyadic rectangle in $I^2$ a positive absolute fraction of pairs are coprime and satisfy the two residue avoidances above. Here are details for uniformity. Sieve first for primes up to a fixed large $B$, excluding simultaneous divisibility and enforcing the avoidances for $p,q$ if in this range. By the Chinese remainder theorem the limiting fraction is bounded below independently of $B,p,q$: usual local factors are $1-1/\ell^2$, and each replacement at an odd prime $\ell$ is $(1-1/\ell)^2-1/\ell^2\ge 1/3$. The interval errors tend uniformly to zero for fixed $B$. Larger common prime factors cost $O(\sum_{j>B}j^{-2})$, since the fraction of multiples of $j$ in $[D,2D)$ is at most $2/j$. Avoidances at primes above $B$ cost $O(1/B)+o(1)$. Choose $B$ large, then $R$ large.

The rotation conditions remove at most a further $O(1/K)$ fraction on each rectangle. There are $\gg(\tau L)^2$ full dyadic rectangles and each contributes $\gg 1$ to the harmonic weight. This proves (3) and (4).

## Passing to primes, even for short ranges of residues

If $T\ge m^2$, Brun–Titchmarsh directly transfers the exceptional fraction of units to an upper bound on the number of exceptional primes. To reach the stated count we want to go well below $m$, down to just over $\sqrt m$. We use the fact that the second moment above can be expanded into tests of one or two intervals applied to multiples of the **inverse** residue.

More precisely, the next estimate holds for **any** odd squarefree modulus $m$ with at most four prime divisors, $0<\tau\le1/2$ and $T$ large. Suppose

$$
m\le T^{2-\tau}.
$$

For a function $F$ on all residues modulo $m$, write $\mathcal A(F)$ for the sum of absolute values of its Fourier coefficients (expansion in $e^{2\pi i h y/m}$, with coefficients normalized by $1/m$). Write $\mathbb E_* F$ for its mean over the units alone. For $F\ge 0$ we have

$$
\sum_{\substack{T\le t<2T\\ t\ \mathrm{prime},\ (t,m)=1}}
F(t^{-1})
\ll \frac{N(T)}{\tau}\mathbb E_* F+
T^{1-\frac{3}{10}\tau}\log(2m)\,\mathcal A(F). \tag{6}
$$

**Proof.** For $(d,m)=1$ consider the sum over integers $j$ with $T\le dj<2T$ and $(j,m)=1$ of $F((dj)^{-1})$. It is

$$
\frac{T}{d}\frac{\varphi(m)}m\mathbb E_* F
+O\left(\sqrt m\log(2m)\,\mathcal A(F)\right).
$$

Indeed for a single frequency $h$ the summand, extended by zero to nonunits, is periodic with mean $(\varphi(m)/m)\mathbb E_* F$ for that character. To bound the discrepancy, reduce $h/m$ to denominator $l$. Impose coprimality to $m/l$ by inclusion-exclusion, writing $j=e k$ for $e\mid m/l$. Since $m$ is squarefree, this leaves at most $16$ sums of $e^{2\pi i a k^{-1}/l}$ over units $k$ in intervals, with $(a,l)=1$. The discrepancy of each from interval length times its periodic mean is $O(\sqrt l\log(2l))$. This is clear for $l=1$. Otherwise remove whole periods and expand the remaining interval indicator in Fourier characters modulo $l$. Its Fourier coefficients have absolute sum $O(\log(2l))$ by geometric summation, since for $0<|h'|\le l/2$ each is $O(1/|h'|)$. After subtracting the mean, the zero frequency drops out. Each complete twisted sum is $O(\sqrt l)$ by the Chinese remainder theorem and [Weil's bound for Kloosterman sums, Theorem 1 in Harcos's notes](https://users.renyi.hu/~gharcos/weil.pdf): at each prime the inverse coefficient is nonzero and a zero linear coefficient gives a sum of $-1$. Interval endpoints cost $O(1)$. The means after inclusion-exclusion agree with the original periodic mean, as is also seen by taking an interval of length $m$.

For clarity, take $z=T^{\tau/20}$ and use squarefree indices $d\le z$ coprime to $m$. Put

$$
G=\sum_d\frac{1}{\varphi(d)},\quad y_d=\frac{\mu(d)}{\varphi(d)G},\quad
\lambda_d=d\sum_{d\mid l} \mu(l/d)y_l
$$

with all indices in this set. Then $\lambda_1=1$, $|\lambda_d|\le d$, and

$$
\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
=\sum_l\varphi(l)\left(\sum_{l\mid d}\lambda_d/d\right)^2
=\sum_l\varphi(l)y_l^2=1/G
$$

by expanding the gcd and applying Möbius inversion; $[d,e]$ denotes the lcm. Also $G\gg\log z$: summing $1/k$ over all $k$ with radical $d$ gives $1/\varphi(d)$, so $G$ dominates the harmonic sum to $z$ restricted to integers coprime to $m$. This restricted sum times $m/\varphi(m)$ dominates the unrestricted sum by splitting off the primes dividing $m$.

Majorize the prime indicator in $[T,2T)$ by $(\sum_{d\mid t}\lambda_d)^2$. Apply the interval estimate at each lcm in the expansion. The main term is at most $T\mathbb E_* F/G$ and the error is $O(z^4\sqrt m\log(2m)\mathcal A(F))$, proving (6).

**Application.** Return to $m=pqrs$ and $\tau=L^{-\kappa/4}$. Let $y$ stand for $t^{-1}$ and define $D(y)$ to be the hit count and $B(y)$ the count of hit–spoiler incidences, counting separately each factor in $O(b)$ that spoils a hit. In these definitions put $b=ay\bmod m$, even on nonunits. Take

$$
F(y)=(D(y)-\nu)^2/\nu^2+B(y)/\nu.
$$

If there is no unspoiled hit then $B\ge D$, so $F\ge 3/4$. We proved $\mathbb E_* F\ll 1/K$. Moreover

$$
\mathcal A(F)\ll R^{(2/25)\tau}(\log T)^C
$$

for some absolute $C$. Indeed each hit is an interval union (at most $2w$ pieces) on $ay\bmod wrs$ and each spoiler a union of at most two intervals on $ay\bmod U$. Interval indicators have Fourier absolute sum $O(\log(2m))$ as above; pullback along a homomorphism does not increase this sum. It is submultiplicative by convolution, and there are at most $R^{(2/25)\tau}$ ordered pairs of candidate strips.

Since $R\le T$ and $\tau\ge(\log T)^{-\kappa/4}$, the error in (6) is $\ll T^{1-(11/50)\tau}(\log T)^{C+1}$, negligible compared with $N(T)/K$. The main term costs $O(N(T)/(\tau K))$. Counting also the exceptions in (4), for $m\le T^{2-\tau}$ the number of products in the box for which no $b$ passes (1) with $H=\lfloor(\log r)^{2-\epsilon}\rfloor$ is at most

$$
O\left((\log R)^{-3\kappa/4}
N(P)N(Q)N(R)N(S)N(T)\right). \tag{7}
$$

This also gives an infinite region for **every fixed** $p,q$: the first-pair distance is then a positive constant, so the exceptional bound holds on the $R,S,T$ scales alone as $R$ grows. For example one can take $R=S$ and $T=R^5$.

## Counting indices

Take $x/2<n\le x$ and put $J=\log\log x$. For each choice of the first four dyadic scales there are $O(1)$ choices for $T$, and $\log T\asymp\log x$. After taking out $O(x/\log x)$, each of the first four scales $Z$ contributes the weight $1/\log Z$. Its sum is $O(J)$, or $O(1)$ over any fixed power range $Y\le Z\le Y^C$ with $Y\ge2$.

* Summing (7) costs only $O(J)$ in these weights. The sums over $P,Q\le R$ cost $O((1+\log\log R)^2)$, summable over dyadic $R$ against $(\log R)^{-1-3\kappa/4}$. Only the $S$ sum remains. Bounded $R$ is included by the trivial estimate.
* For $m>T^{2-\tau}$ and $R$ large we have $S\gg T^{1/4}$, since $m<(2S)^4$. If $Q>T^{1/8}$, all three scales $Q,R,S$ cost $O(1)$ each, leaving only $P$. Otherwise $m\le16Q^2RS\le16Q^2RT$ gives $R\gg T^{3/4-\tau}$, so $\log R\asymp\log x$. Moreover

$$
0\le \log(T/R)\le 2\log Q+\tau\log T+O(1).
$$

Hence $x/(p q)$ lies between $R^3$ and $16T^3$. For fixed $P,Q$, $\log R$ is confined to an interval about $\frac13\log(x/(P Q))$ of length $O(\log Q+(\log x)^{1-\kappa/4})$. Its total dyadic weight is $O(\log Q/\log x+(\log x)^{-\kappa/4})$. The $S$ sum costs $O(1)$ as $S\gg T^{1/4}$. Even after summing the bound for $R$ with weight $1/\log Q$ this is $O(1)$, leaving $O(J)$ in all.

Summing the dyadic shells proves the theorem. For comparison the same count without restrictions is $O(xJ^4/\log x)$, and the matching lower bound follows by taking the four smaller primes below $x^{1/10}$ and counting the last by the prime number theorem: the sum of reciprocals of the products of four distinct such primes is $\gg J^4$ by the prime harmonic sum.

## Sharpness of the count for the certificate

We show that (1) **never** passes for $(p,q,r)=(3,5,7)$ and $H\ge 1$. This already gives $\gg x\log\log x/\log x$ failures: take $7<s\le x^{1/4}$ and count primes $x/(210s)<t\le x/(105s)$ by the prime number theorem. Yet the coefficient of $X^7$ is always $-2$ here: through degree seven the Möbius product for $\Phi_n$ agrees with $(1-X^3)(1-X^5)(1-X^7)/(1-X)$.

Write $\Delta_d(x)$ for distance to $d\mathbb Z$, and set

$$
R_0(x)=\frac{\Delta_3\Delta_5\Delta_7\Delta_{105}}
{\Delta_{15}\Delta_{21}\Delta_{35}}(x),\qquad
G_0(x)=\Delta_1(x)/R_0(x).
$$

A passing $b$ must be a unit modulo $105s$, since otherwise $O(b)=0$. For units, separating divisors according to divisibility by $s$ gives

$$
O(b)/E(b)=R_0(b)G_0(b/s).
$$

Indeed $d_U(b)=\Delta_U(b)/U$, the products of the $U$ on both sides cancel, and $\Delta_{sU}(b)=s\Delta_U(b/s)$.

* On integer units modulo $105$, we have $1/48\le R_0\le 10$. For the lower bound use $\Delta_3=1$, $\Delta_{35}\le\Delta_{105}$, $\Delta_{15}\le 5+\Delta_5\le6\Delta_5$ and $\Delta_{21}\le 7+\Delta_7\le8\Delta_7$. For the upper bound put $d=\Delta_{35}$. We have $R_0\le\Delta_{105}/d$ by divisibility. If $d\ge4$, use $\Delta_{105}\le35+d$; if the nearest multiple of $35$ is a multiple of $105$, use $\Delta_{105}=d$. Otherwise for $1\le d\le3$, that multiple is at distances $5,7$ from $15\mathbb Z,21\mathbb Z$, respectively. Thus $R_0\le 2(35+d)/((5-d)(7-d))<10$, since $\Delta_5\le2$ and $\Delta_7\le d$.
* For nonintegers $x$, we have $2\Delta_1(x)/105\le G_0(x)\le 105$. The lower bound follows by matching each singleton with a multiple among the pair divisors and using $\Delta_{105}\le105/2$. For the upper bound choose nearest multiples of $3,5,7$. If distinct, their distances in increasing order are at least $e,1-e,1+e$ respectively, with $e=\Delta_1(x)$. Since $\Delta_{35}\le\Delta_{105}$, this gives $G_0\le (15/2)(21/2)/(1-e^2)\le105$. If all coincide then every distance in $R_0$ is the same, giving $G_0\le1$. If exactly two coincide, let their common distance be $D$ and the remaining distance $F$. The corresponding pair divisor also has distance $D$. Cancel it against one singleton and bound one remaining pair distance by $\Delta_{105}$. This gives $G_0\le(35/2)e/(DF)\le35$ since $e\le\min(D,F)$ and $D+F\ge1$.

Consequently, using $\Delta_1(bt/s)\ge1/s$,

$$
\frac{O(b)E(bt)}{m E(b)O(bt)}
\le \frac{10\cdot48\cdot105\cdot(105s/2)}{105s}
=25200<2^{15}.
$$

Thus improving the order of the exceptional count for flatness requires something beyond (1) alone.
