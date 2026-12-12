# An asymmetric lift for Ruzsa numbers

**Theorem.** For every positive integer $m$ there is a subset $A$ of $\mathbb Z/m\mathbb Z$ such that

$$
1\le \sigma_A(t)=\#\{(x,y)\in A^2:x+y=t\}\le88
$$

for every residue $t$. Pairs are ordered and the diagonal is included. Thus **$R_m\le88$**.

This improves the [uniform bound 96](PROOF_96.md). It is partial progress on [Ding, Li, Li, Niu and Zhao, Conjecture 2.3](https://arxiv.org/abs/2606.11069v1), not a resolution of their conjecture $R_m=6$ for $m\ge40$.

The previous proof lifted a whole basis of cap 32 and paid three times that cap. Instead we use a **different length for each of three types**. The mixed pair $01$ can afford one very short interval if the other is long enough. We assign fewer middle digits to the type with the long interval. This keeps coverage but shifts the cost away from pairs that can contribute at many lifts of a sum.

## The construction

For $m\le1936$ take the residues of $0,\ldots,43$ and $0,44,\ldots,43\cdot44$. Division by 44 gives coverage; fixing the first summand forces the second, so the cap is at most 88.

Otherwise take a prime $p\ge11$ with $16p^2\le m\le32p^2$. This is precisely the [prime interval used for 96](PROOF_96.md#prime-interval). Alternatively, for $\sqrt{m/32}\ge33$ use [Ding, Sun and Zhao, Lemma 2.3](https://arxiv.org/abs/2607.06167v1); below that threshold $11,13,17,23,31,43$ give overlapping intervals. Write $P=8p^2$, so $2P\le m\le4P$.

Write $g=\gcd(m,8p)$. Choose a unit $v$ modulo $P$ with $vm\equiv g\pmod{8p}$. Indeed $m/g$ has an inverse modulo $8p/g$. Choose a representative of that inverse not divisible by either 2 or $p$ (by the Chinese remainder theorem at any of these primes not already dividing $8p/g$). This also works for $8p/g=1$.

Use the parabola slopes from the same authors' construction for $8p^2$, but change their digit sets. Over $\mathbb F_p$ choose a nonsquare $s$ outside $\{-1,-3,-1/3\}$, possible since there are $(p-1)/2$ nonsquares. Set

$$
(k_0,k_1,k_2)=(s+1,s(s+1),2s),\qquad
\begin{array}{c|ccc}
 &D_0&D_1&D_2\\
g\ne2p&\{0,1\}&\{6,7,9,11,13\}&\{3,4,6,7\}\\
g=2p&\{0,2\}&\{8,9,10,13,14\}&\{4,5,7,8\}
\end{array}
$$

With $[x]$ the least nonnegative representative, let $A_i$ consist of the residues modulo $P$ of

$$
[x]+p(a+8[k_i x^2]),\qquad x\in\mathbb F_p,\quad a\in D_i.
$$

Put $b=\lfloor m/2\rfloor$ and $j=\lfloor(m+1)/4\rfloor$. Use the following half-open intervals of integers:

$$
J_0=[0,P+m),\qquad J_1=[b,b+P),\qquad J_2=[j,j+P+b).
$$

Take all integers in each $J_i$ whose product with $v$ modulo $P$ belongs to $A_i$. Their union, reduced modulo $m$, is $A$. Repetitions do not matter: bounding the count before discarding duplicates is safe.

## Coverage

Put $f=7$ in the first digit scheme and $f=9$ in the second. Write any target modulo $P$ as $[c]+p(e+8[d])$ with $f\le e\le f+7$ by subtracting $fp$ and using radices $p,8,p$. For types $i,l$, the system

$$
x+y=c,\qquad k_i x^2+k_l y^2=d
$$

has as many solutions as there are square roots of

$$
(k_i+k_l)d-k_i k_l c^2,
$$

since each $k_i+k_l$ is nonzero and the root is $(k_i+k_l)x-k_l c$. For $01$ and $22$ the discriminants are $(s+1)^2(d-sc^2)$ and $4s(d-sc^2)$ respectively. At least one type works. The carry $q$ in $[x]+[y]=[c]+pq$ is 0 or 1. Both $D_0+D_1$ and $D_2+D_2$ contain all integers from $f-1$ through $f+7$, so supply digit sum $e-q$.

Write $J_i=[L_i,U_i)$. For an ordinary integer sum $t$, its possible first coordinates before imposing the residue conditions are

$$
J_i\cap[t+1-U_l,t+1-L_l).
$$

This contains at least $P$ consecutive integers for $01$ when $P+b\le t+1\le P+b+m$, and for $22$ when $P+2j\le t+1\le P+2j+2b$. If $m$ is even then $2j=b$ or $b-1$; if odd then $2j=b$ or $b+1$. The two ranges therefore share at least $m$ consecutive integers. For each such sum represent $vt$ modulo $P$ as just proved. Then choose the first coordinate in the required residue class using invertibility of $v$. This proves coverage modulo $m$.

## Counting by types

Use the order $00,11,02,12,01,22$ for six-entry rows. For $t$ let $K_{il}$ be the least nonnegative $k$ such that at least one of

$$
U_i-L_i,\quad U_l-L_l,\quad t+1-L_i-L_l,\quad U_i+U_l-t-1
$$

is at most $kP$. These bounds come from the intersection above. Thus any fixed ordered residue pair modulo $P$ has at most $K_{il}$ lifts with sum $t$. Interchanging the types preserves $K_{il}$.

Consider all sums $t$ in one residue class modulo $m$. Order the three closest to $C=P+m-1$ as follows: take the unique $x$ with $-m/2\le x-C<m/2$, set $\delta=1$ if $x\ge C$ and $-1$ otherwise, and take $y=x-\delta m$, $z=x+\delta m$. All other sums have distance at least $3m/2\ge P+m$ from $C$ and cannot occur.

The three rows of $K$ are bounded entrywise by one line of this table. Each string gives the six entries in the order above. The caps in the last three columns are joint, not sums of three independent maxima.

| Case | $x$ | $y$ | $z$ | Small step | $g=2p$ | $g=4p$ |
|---|---|---|---|---|---|---|
| I | 312112 | 202111 | 100000 | 88 | 88 | 88 |
| II | 413112 | 201011 | 101000 | 86 | 86 | 84 |
| III | 302112 | 302111 | 000000 | 80 | 86 | 78 |
| IV | 413112 | 202011 | 100000 | 88 | 86 | 84 |
| V | 513113 | 201000 | 101000 | 88 | 88 | 84 |
| VI | 403112 | 302011 | 000000 | 78 | 80 | 76 |

Here is a direct check of the table. Write $a=m-b$, $\epsilon=a-b$ and $\eta=a-2j$, so $\epsilon,\eta\in\{0,1\}$. Define offsets by subtracting $P$ from the left and right bounds for the intersection at $C$:

$$
\begin{aligned}
L&=(m,\epsilon,m-j,a-j,a,b+\eta),\\
R&=(m,-\epsilon,b+j,j-\epsilon,b,b-\eta).
\end{aligned}
$$

For $\delta=1$ put $(\alpha,\beta)=(R,L)$, and for $\delta=-1$ reverse them. With $u=|x-C|$, upper bounds on intersection lengths for $x,y,z$ are respectively

$$
P+\alpha-u,\qquad P+\beta+u-m,\qquad P+\alpha-u-m
$$

entrywise (a nonpositive bound means empty). Also each intersection length is at most the shorter interval length.

Use $0\le u\le a-1$ on the right, $1\le u\le b$ on the left. Initially the three block rows are bounded by $513113,302111,101000$ respectively: for example $\alpha_{22}-u\le b$, $\beta_{22}+u\le m$, and $\beta_{02}+u-m\le\max(b-j,j)\le P$. For $11$ in the second row, $\beta_{11}+u-m\le-b$ in either orientation.

If $K_{11}(x)=K_{00}(z)=0$, then $u\ge P$ by the $00$ intersection at $z$. This removes $02$ at $z$ and bounds $00,22$ at $x$ by 4 and 2. Thus **VI** suffices if $K_{12}(y)=0$. Otherwise, when the two vanishings do not both hold, $u\le P$ (since $\alpha_{11}\le1$), so $K_{00}(y)\le2$.

- If $K_{12}(y)>0$, then $u>m-P-\beta_{12}$. Since $\beta_{12}\le P$ and $\alpha_{22}\le\alpha_{02}\le m-\beta_{12}$, this bounds $00,02,22$ at $x$ by 3, 2, 2. It also removes $02$ at $z$ as $2P\le m$. Use **III** if both vanishings hold, **I** otherwise.
- In the remaining cases $K_{12}(y)=0$ and $K_{00}(y)\le2$. If $K_{02}(y)>1$, then $u>m-\beta_{02}$. Use $\beta_{02}\le3P$, $\alpha_{22}+\beta_{02}\le m+P$, and $\alpha_{02}+\beta_{02}=m+b\le2m-P$ to bound $00,22$ at $x$ by 4, 2 and remove $02$ at $z$. This gives **IV**.
- Otherwise, if $K_{01}(y)>0$ or $K_{22}(y)>0$, put $w=\max(\beta_{01},\beta_{22})$. Then $u\ge m-P-w+1$. Since $w\le2P$ and $\alpha_{22}+w\le m+1$, this bounds $00,22$ at $x$ by 4, 2, giving **II**.
- The remaining bounds give **V**.

All offset inequalities here follow by substituting $m=4n+r$ for $0\le r<4$, with $2P\le m\le4P$.

## Weighted digit calculation

For each ordinary sum $t=x,y,z$ write $vt$ modulo $P$ as above but with $0\le e\le7$. The digit equation now has the form

$$
a+a'+q=e+8h,\qquad 0\le h\le3,
$$

since each digit lies in $[0,14]$. The high target in the parabola system is $d-h$. For fixed $e,h$ and the table row $k$, put

$$
w_{il}=k_{il}\max_{q\in\{0,1\}}
\#\{(a,a')\in D_i\times D_l:a+a'+q=e+8h\}.
$$

Each root fixes $x,y$ in the field and hence the carry before the digits are chosen. The number of ordered representations from this layer is at most

$$
2w_{00}+2w_{11}+4w_{02}+4w_{12}+\max(4w_{01},2w_{22}).
$$

Indeed each type has at most two roots and mixed types count both orientations. For $01$ and $22$, either one type has no roots or both have one root; in the latter case $2w_{01}+w_{22}$ is at most the displayed maximum. Crucially, the block counts are included **before** taking this maximum.

Sum this over $h=0,1,2,3$ to obtain $F(k,e)$. To finish, maximize

$$
F(k_x,e)+F(k_y,e+r)+F(k_z,e+s')
$$

over $e=0,\ldots,7$ and the following offsets, taking the digit arguments modulo 8. Indeed, the middle digit is $\lfloor vt/p\rfloor\bmod 8$, and the three products differ from the first by $0,\pm vm,\mp vm$.

- If $g\le p$ or $g=8p$, use $r,s'\in\{-1,0,1\}$ (small step).
- If $g=2p$, use $(r,s')=(2,-2)$ or $(-2,2)$.
- If $g=4p$, use $(4,4)$.

These exhaust the divisors of $8p$ since $p\ge11$. This gives exactly the last three columns above; [verify.py](verify.py) reproduces the finite calculation with integer arithmetic. Each cap is at most 88. Every ordered pair after reduction modulo $m$ comes from at least one pair of lifted integers, completing the proof.

## Verification

The [Lean proof](../../lean/Conjectures/DingLiRuzsaNumbersRMSix.lean) establishes `DingLiRuzsa.uniform88` for every nonzero natural modulus. It shares the elementary prime-interval proof and the parabola lemmas with the bound of 96. In particular, it does not assume the prime-window lemma of Ding, Sun and Zhao. The six profiles and the joint digit bound are proved in Lean; the Python calculation is independent.

One indexing detail: Lean counts nonnegative lifts of a residue $t$ as $t,t+m,t+2m$ before reordering them. When $x<m$ and the third sum in the distance ordering would be negative, $x+2m$ is too large to occur. Its count is zero, so we can use the digit of $v(x-m)$ modulo $P$ for the third term just as in the table.
