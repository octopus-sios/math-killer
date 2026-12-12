# Distinct cyclic adjacent sums in all odd cyclic groups

**Theorem (cyclic case of Z.-W. Sun's [Kourovka Notebook 21.130](https://arxiv.org/abs/1401.0300v51)).** Let $m$ be odd and positive. Every subset $A$ of $\mathbb Z/m\mathbb Z$ of size $n>2$ admits a cyclic listing whose $n$ neighboring sums are distinct, **including the closing sum**.

See [the exact question](SOURCE.tex), also [Sun, Conjecture 3.3(i)](https://arxiv.org/pdf/1309.1679#page=9). This also works for a subset of a finite abelian group of odd order if a homomorphism to a cyclic group separates its members: its image group is cyclic of odd order, so order the image of the subset and lift. The general noncyclic case is not settled here.

The gain over our [odd-size result](PROOF.md) and [prime result](PROOF_PRIME_EVEN.md) is arbitrary **even size in odd composite order**, with no injective prime projection required. The proof uses the weave and prefix lemma of the prime result. Two further short permutations sharpen that lemma enough to avoid any density estimates or number-theoretic hypotheses on the prime factors.

## Scope relative to other results

* **Ali Raza Jatoi** (Dec 8, 2026, [Zenodo 24961329](https://zenodo.org/records/24961329)) proves Kourovka 21.130 for all finite odd-order abelian groups on sizes $3\text{–}8$ (computer-assisted for $5\text{–}8$) and for any fixed size $n$ when every prime factor of the group order exceeds $2^{n-1}$ (no Lean artifact in the archive). Thus our new increment in the odd cyclic setting is arbitrary even sizes $n \ge 10$ (and all small-prime-factor composite odd orders) with an end-to-end Lean 4 proof (`SunOddCyclic.odd_cyclic` and `SunOddCyclic.of_projection` in [`SunOddCyclicComposite.lean`](../../lean/Conjectures/SunOddCyclicComposite.lean)).
* [Mosahab, Theorem 1.1](https://doi.org/10.2139/ssrn.7166164) treats initial intervals (hence also affine copies under automorphisms). Whole odd-order abelian groups and single omissions up to translation follow from [Beals, Gallian, Headley and Jungreis](https://doi.org/10.1016/0097-3165(91)90034-E). We use their cyclic single-omission construction explicitly below.
* For sufficiently large odd-order abelian groups of order $N$, the range $|A|-1\ge N-\sqrt N$ already follows by specializing [Müyesser and Pokrovskiy, Theorem 6.9; compare the proof of Corollary 6.11](https://doi.org/10.1007/s00222-025-01328-x). Pick $z\in A$ and distinct $x,y\in A$ with $x+y=2z$ (the intersection of $A$ and $2z-A$ has size at least $2|A|-N>1$). Reserve $x+y$ from the palette of pointwise doubles of $A$. Doubling is injective, so the remaining palette has size $|A|-1$ and sum $x+y+2\sum_{a\in A\setminus\{x,y\}}a$. This gives the prescribed rainbow path from $x$ to $y$ with interior $A\setminus\{x,y\}$, which closes. Here we cover all sizes and orders in the odd cyclic setting.

## 1. What failure of the weave implies

We recall the precise input from the [prime proof](PROOF_PRIME_EVEN.md), spelling out where the assumption of primality can be dropped. Write the sorted integer lifts as $a_i$, extended by $a_{i+n}=a_i+m$, and put $G_i=a_{i+1}-a_i$. For odd $n=2r+1$, the closed order

$$
a_r,a_0,a_{r+1},a_1,\ldots,a_{2r-1},a_{r-1},a_{2r},a_r
$$

works: sums increase strictly from $a_r+a_0$ to $a_r+a_{2r}$, a span less than $m$.

Suppose $n=2r$, $r\ge2$, and no cycle works. Define

$$
U_{2i}=a_i,\quad U_{2i+1}=a_{i+r},\quad
S_j=U_j+U_{j+1},\quad H_j=S_{j+1}-S_j=U_{j+2}-U_j.
$$

Thus $H_{2i}=G_i$, $H_{2i+1}=G_{i+r}$. Each path on $U_{2i},\ldots,U_{2i+n-1}$ lists $A$, with sums strictly increasing in $[S_{2i},S_{2i+n})$, of length $m$. Its closing sum $D_i=a_{i-1}+a_i+m$ lies strictly between its extreme path sums. Hence $D_i=S_{F_i}$ with $2i<F_i<2i+n-2$. The indices increase strictly with $F_{i+n}=F_i+2n$. Either all steps are two or some step is one.

**Constant steps.** The argument in “Constant step two” of the prime proof, up to (but not including) the contradiction from a proper period, gives:

* if $r=2$, the gaps have period two;
* if $r=2s+1$, they have period $s$;
* if $r=2s\ge4$, they have period $3s-1$.

Indeed averaging gives $F_i=2i+r-1$; the argument about opposite arcs uses only oddness of $m$, so for $r>2$ the end swap forces $G_i=H_{F_i}$. Together with period $n$, these periods imply period two for odd $r$ (since $n-4s=2$) and period four for even $r>2$ (since $3n-4(3s-1)=4$).

**A step of one.** Renumber at this cut, so $F_0=t$, $F_1=t+1$. Then $2\le t\le n-3$, $g=H_0$, $k=H_{n-1}$, and $H_t=g+k$. The prefix through $U_{t+2}$ is blocked: for any $j\le t$, there is no permutation of $U_0,\ldots,U_{j+2}$ starting at $U_2$ and ending at $U_{j+2}$ with distinct sums in $[S_0,S_{j+1}]$ avoiding $S_t+g$. Otherwise append the rest unchanged and close with that avoided sum. Likewise the reversed, negated path starting at $-U_{n+1}$ has increments $H_{n-1-j}$ and parameters $n-1-t,k,g$.

Apply “A step of one” and the prefix lemma of the prime proof, stopping just **before** the deduction $g=1$. The argument uses only positivity, the two blockages, the closing identities, and oddness of the sum of the $n$ increments. It yields

$$
k=g,\qquad H_j\in\{g,2g\}\quad(0\le j<n).
$$

Thus every circular gap is $g$ or $2g$. Both lengths occur because $H_t=2g$.

## 2. Disposing of the periods

If the gaps have period $d$ dividing $n$, then $a_{i+d}=a_i+b$ with $b=a_d-a_0$. Write $\ell=n/d$, so $m=\ell b$. The set consists of $d$ full residue classes modulo $b$, and $\ell,b$ are odd.

For $d=2$, write the classes as $x,y$ modulo $b$. Concatenate the progressions $x+jb$ and $y-jb$ for $0\le j<\ell$. Internal sums are distinct within each progression by oddness of $\ell$. Modulo $b$ the internal sums and bridges belong respectively to the three different classes $2x,2y,x+y$. The bridges have sums $x+y-b,x+y+b$ modulo $m$, different since $\ell>1$ is odd.

For $d=4$, the four representatives can be ordered cyclically with different sums modulo $b$. Indeed, among the three partitions into pairs at most one has equal sums, since two such equalities would give equal doubles of two distinct representatives. Put the pairs of that partition, if any, on the diagonals. Repeat the ordered block translated by $jb$ for $0\le j<\ell$. Sums at different positions within the block are distinct modulo $b$. At any fixed position they are a constant plus $2jb$ modulo $m$, including at block boundaries, so are again distinct.

This rules out constant steps in **any** coordinates. For a different use of quotient lifting, with compatible orders on the quotient and its single deletion rather than an arbitrary prescribed subset, see [Javaheri, Lemma 2.5](https://arxiv.org/pdf/2512.08830#page=3).

## 3. Two forbidden hole distances

The step-one conclusion implies $g\mid m$. Subtract $a_0$ and divide by $g$ to work in $\mathbb Z/M\mathbb Z$, $M=m/g$. A good cycle there would give a good original cycle, by multiplying back and translating. In these coordinates the gaps are one or two and some pair of elements differs by one.

Call missing residues holes. No two holes can differ by **two or four**. Indeed, divide the set by that unit. The transformed set would have consecutive holes, hence a gap of at least three. But in the transformed coordinates we must again have gaps $g',2g'$ with $g'\mid M$. Some pair still has unit difference, so $g'=1$, a contradiction. In particular no two consecutive circular gaps are both two.

## 4. A sharper blocked-prefix lemma

Return to the step-one cut, measuring increments in the normalized units of Section 3, so $H_0=1$, $H_t=2$. The blockages are unchanged: translation and positive rescaling act by the same increasing affine map on all the sums, including the forbidden one. We claim that **before** $t$ the only possible two is at index $3$. Apply the same claim in reverse: **after** $t$ the only possible two is at $n-4$.

Here are the details for the forward claim. The first $\min(3,t)$ increments are one by the prefix lemma. This suffices for $t\le4$. For $t\ge5$, that lemma's proof gives

$$
(H_3,H_4)\in\{(1,1),(2,1),(2,2)\}.
$$

The last case forces $H_5=2$ by the test $23016547$ there (also true if $t=5$). This is impossible: $H_3,H_5$ are consecutive circular gaps. Hence $H_4=1$. As in that proof we may induct on the suffix starting at index four with parameter $t-4$: a successful suffix would be preceded by $2301$, contributing exactly the first four original sums in a different order including the link. The condition against simultaneous twos at indices two apart is inherited, since throughout the increment word, also in reverse, such indices correspond to adjacent circular gaps. Induction therefore leaves only index $7$ to check besides index $3$.

Suppose $7<t$ and $H_7=2$. Then $H_4=H_5=H_6=1$. The following permutations of initial vertex indices (with $a$ denoting index ten in the table only) give the displayed sums after subtracting $S_0$:

| Condition | Order | Sums |
| --- | --- | --- |
| $H_3=1$ | $2105438769$ | $1,0,2,4,3,5,7,6,8$ |
| $H_3=2,H_8=1$ | $2301894567a$ | $2,1,0,4,10,8,5,6,7,9$ |
| $H_3=2,H_8=2$ | $2105478963a$ | $1,0,3,5,6,8,10,9,4,7$ |

The first row has maximum below $S_8-S_0=9$; the others have maximum $S_8-S_0=10$. Thus all avoid $S_t+1$, have distinct sums in the allowed interval, and contradict blockage. This proves the claim.

The two extra possibilities cannot both occur. If they did then $3<t<n-4$, and

$$
(G_{r-2},G_{r-1},G_r,G_{r+1})=(H_{n-4},H_{n-2},H_1,H_3)=(2,1,1,2).
$$

The two holes here differ by four, forbidden by Section 3. Thus there are at most two twos, and since $M$ is odd and $n$ even there is precisely one. We have reduced to a single omission.

## 5. Closing the single omission

Translate the omission to zero. Here $M=2r+1$. For completeness, use the order of [Beals et al., Theorem 7.3](https://doi.org/10.1016/0097-3165(91)90034-E). Let $v_i$ be the representative of $r-2i$ modulo $2r$ in $[1,2r]$ for $0\le i<r$, and set $v_{r+i}=M-v_i$. The two halves list the two parities. Sums in the second half are negatives of the first, counting both bridges. For the first $r-1$ internal sums the formula is

$$
2r-2-4i-\mathbf 1_{2i\ge r}-\mathbf 1_{2i+2\ge r}\pmod M.
$$

At the transition $i=\lfloor(r-1)/2\rfloor$ this is $\pm1$. Before and after it the absolute values together give $4,6,\ldots,2r-2$ once each (one side gives the multiples of four, the other the even nonmultiples). The first bridge gives $2$. These values and their negatives are all distinct modulo $M$, since the only odd absolute value is one and none is $M-1$. This finishes the proof.

## Lean verification

[Lean source](../../lean/Conjectures/SunOddCyclicComposite.lean): `SunOddCyclic.odd_cyclic` proves the theorem, and `SunOddCyclic.of_projection` gives the lifting corollary for any additive homomorphism to an odd cyclic group that is injective on the set. [`HasCycle`](../../lean/Conjectures/SunCyclicSums.lean) requires a bijection from indices $0$ through $n-1$, repetition of the initial entry at $n$, and injectivity of the sums on all $n$ indices. The shared [weave proof](../../lean/Conjectures/SunEvenPrimeCycles.lean) now separates the odd-modulus dichotomy (`OddFrame.dichotomy`) from its prime specialization.

The formal proof keeps the original units instead of dividing by $g$: $g$ divides $m$ and all differences, and is itself realized as a difference. Thus it is unchanged by invertible dilations. In the coset containing the set, any two consecutive sites spaced by $g$ include a member; rescaling by the inverse of two or four gives the forbidden distances $2g,4g$.
