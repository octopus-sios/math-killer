# A factor-three comparison for Ruzsa numbers

For a subset $A$ of $\mathbb Z/m\mathbb Z$, count **ordered** pairs in $A^2$ of sum $t$ by $\sigma_A(t)$, including the diagonal. Write $R_m$ for the least $r$ for which some such $A$ has $1\le \sigma_A(t)\le r$ everywhere.

**Theorem.** For positive integers $P,m$,

$$
2P\le m\le 4P \quad\Longrightarrow\quad R_m\le 3R_P.
$$

Consequently **$R_m\le 96$ for every positive integer $m$**.

This improves the uniform bound 128 in Yuchen Ding, Yu-Chen Sun and Lilu Zhao, [*An improved upper bound on the Ruzsa number*, arXiv:2607.06167v1, Theorem 1.1](https://arxiv.org/abs/2607.06167v1). We use their Theorem 1.3 but change how the construction is transferred. The [Ding–Zhao comparison, Lemma 2.4](https://arxiv.org/pdf/2307.12311), used in their proof, gives a factor of four for $\tfrac32P\le m<2P$; our factor three applies in a different range.

The open target is Conjecture 2.3 of Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu and Xiamiao Zhao, [*Adjacent comparison bounds and extremal sets for Ruzsa numbers*, arXiv:2606.11069v1](https://arxiv.org/abs/2606.11069v1). The bound here is partial progress, not a proof of $R_m=6$ for $m\ge40$.

## The transfer

Take a basis $A$ modulo $P$ with cap $R_P$. Set $L=P+\lfloor m/2\rfloor$ and take

$$
B=\{x:0\le x<L,\ x\bmod P\in A\}.
$$

Since $L\le m$, these are distinct representatives modulo $m$.

For an ordinary integer sum $s$, the possible first coordinates before imposing membership in $A$ are the integers in

$$
I_s=[0,L-1]\cap[s-L+1,s].
$$

In any $P$ consecutive such coordinates, exactly $\sigma_A(s\bmod P)$ choices work: each first residue is visited once, and the second coordinate is forced. Thus every $s$ with $P-1\le s\le 2L-P-1$ occurs. This is $2L-2P+1\ge m$ consecutive sums.

For $0\le t<m$ the only possible lifts of a sum are $t$ and $t+m$. If $I_{t+m}$ is empty, the first interval has length at most $L\le 3P$. Otherwise the two lengths satisfy a joint bound:

$$
|I_t|+|I_{t+m}|\le (t+1)+(2L-1-t-m)=2L-m\le 2P.
$$

So one interval has at most $P$ points and the other at most $2P$. In either case the intervals together split into at most three blocks of at most $P$ consecutive points. Each block gives at most $R_P$ representations, proving the comparison.

## The uniform bound

For $m\le 1936=44^2$, take the residues of $0,\ldots,43$ and $0,44,\ldots,43\cdot44$. Euclidean division gives coverage; fixing the first summand gives at most one second summand, so the cap is at most 88.

For $m\ge1936$ choose a prime $p\ge11$ with $16p^2\le m\le 32p^2$. For instance, for $\sqrt{m/32}\ge33$ this follows from [Ding, Sun and Zhao, Lemma 2.3](https://arxiv.org/pdf/2607.06167v1), since $2/\sqrt3<\sqrt2$. Below that threshold the intervals for $p=11,13,17,23,31,43$ overlap and cover the required range. By their Theorem 1.3, $R_{8p^2}\le32$. Applying the transfer with $P=8p^2$ gives $R_m\le3\cdot32=96$.

### Adjacent corollary (not formalized)

A further consequence is $|R_{m+1}-R_m|\le72$ for all $m$, versus 144 in [Ding, Li, Li, Niu and Zhao, Theorem 1.1](https://arxiv.org/pdf/2606.11069v1): by their Lemma 3.2 the smaller of the two numbers is at least a quarter of the larger, which is at most 96.

## Verification

The Lean file proves the transfer and the uniform bound end to end, including the special-modulus construction and an independent elementary prime-interval argument. The adjacent corollary above uses the cited comparison and is not part of the formalization.

Here are details of the two background inputs as implemented in [Lean](../../lean/Conjectures/DingLiRuzsaNumbersRMSix.lean).

### Prime interval

Define $T(n)$ to be the logarithm of

$$
\frac{(30n)!\,n!}{(15n)!\,(10n)!\,(6n)!}.
$$

The coefficient of $\Lambda(d)$ is $f(\lfloor 30n/d\rfloor)$ with $f(x)=x+\lfloor x/30\rfloor-\lfloor x/2\rfloor-\lfloor x/3\rfloor-\lfloor x/5\rfloor$. It is periodic modulo 30, takes values 0 and 1, and is 1 on $1,\ldots,5$. Thus $\theta(30n)-\theta(5n)\le T(n)\le\psi(30n)$, with the usual Chebyshev functions. The elementary log-factorial estimate with error between $1$ and $1+\log n$ relative to $n\log n-n$ gives

$$
Cn-1-3\log(30n)\le T(n)\le Cn-1+2\log(30n),
$$

where $C=30\log30-15\log15-10\log10-6\log6\ge39\log2$. For an integer $a\ge1024$, comparing $T(14a)$ and $T(10a)$ gives a prime in $(300a,420a]$: use $\theta(50a)\le50a\log4$, $\psi(420a)-\theta(420a)\le2\sqrt{420a}\log(420a)$ and $\log(420a)\le\sqrt a/2$. Indeed these bounds give

$$
\theta(420a)-\theta(300a)
\ge (56\log 2-21)a-\tfrac52\sqrt a>0.
$$

Taking $a=\lfloor\sqrt{m/32}/300\rfloor+1$ works once $m\ge32(300\cdot1024)^2$ since then $297a\le\sqrt{m/32}<300a$. A finite overlapping chain of prime intervals handles the rest.

### Special modulus

Over $\mathbb F_p$ take a nonsquare $s$ avoiding $-1,-3,-1/3$. Use slopes $k_0=s+1$, $k_1=s(s+1)$ and $k_2=2s$. With $[x]$ the least nonnegative representative, take all

$$
[x]+p\bigl(b+8[k_ix^2]\bigr)\pmod{8p^2},\qquad b\in E_i,
$$

where $E_0=\{0,1,2\}$, $E_1=\{6,9,12\}$, $E_2=\{3,4,6,7\}$. This shifts the digits in Ding–Sun–Zhao by 3. Each target has the form $[c]+p(e+8[d])$ modulo $8p^2$ with $7\le e\le14$: first subtract $7p$ and expand in radices $p,8,p$. For low and high targets $c,d$, the equations $x+y=c$, $k_ix^2+k_jy^2=d$ have as many solutions as there are square roots of $(k_i+k_j)d-k_ik_jc^2$, by completing the square. For pairs of types $01$ and $22$ the discriminants are $(s+1)^2(d-sc^2)$ and $4s(d-sc^2)$. So at least one type works. Both digit sumsets cover $6,\ldots,14$, enough to supply any middle target $7\le e\le14$ after the carry $q\in\{0,1\}$ from the low digit.

For the cap, sum over $0\le h\le3$ with digit equation $b+b'+q+8=e+8h$ and high target $d+1-h$. At each $h$, let $w_{ij}$ be the larger number of ordered digit solutions for the two possible carries. Each square root fixes $x,y$ and hence the carry. The combined contribution from types $01,10,22$ is at most $\max(4w_{01},2w_{22})$: either one discriminant is a nonsquare, or both vanish and $2w_{01}+w_{22}$ is at most that maximum. Including the other types gives the bound

$$
2w_{00}+2w_{11}+4w_{02}+4w_{12}+\max(4w_{01},2w_{22}).
$$

Summing over $h$ gives at most 32 for each $e$, checked by finite evaluation in Lean. In increasing order of $e$, the bounds are $28,28,30,32,32,30,28,28$.

Run `python3 verify.py` here to check the prime chain, digit table and mutation tests independently. An optional modulus, e.g. `python3 verify.py 2026`, also constructs and checks one example.
