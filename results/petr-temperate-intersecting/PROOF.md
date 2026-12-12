# Intersecting temperate families: the unrestricted bound for large even ground sets

**Theorem.** For every integer $k\ge 65536$, the maximum size of an intersecting temperate family on $[2k]$ is

$$
L_k=\tfrac12\binom{2k}{k}+\binom{2k}{k+1}+\binom{2k-1}{k+2}.
$$

There is no restriction on the sizes of members. This proves [Petr–Turek, Conjecture 1.7](https://arxiv.org/abs/2406.18437) for all sufficiently large $k$, not for every $k$. Intersecting means any two members meet. Temperate means each member $A$ has at most $|A|$ proper subsets that are members. The lower bound is their lightning: take all $k$-sets through point 1, all $(k+1)$-sets and all $(k+2)$-sets avoiding 1. Two $k$-sets share 1 and every other pair meets by size. Every proper inclusion among members is between consecutive sizes, so this family is temperate.

**Scope and verification.** [Williams](https://arxiv.org/abs/2609.24747) studied the three ranks $k,k+1,k+2$. The up/down calculation in §2 builds on the spectral method in that work; here we keep a gradient remainder and use a virtual middle layer. The [earlier bounds below](#earlier-bounds-and-small-dimensions) cover the entire upper half for every $k\ge2$ and give the unrestricted maximum for $2\le k\le4$. The new theorem allows **every rank simultaneously** for $k\ge65536$. The unrestricted interval $5\le k<65536$ is not covered by these theorems. We do not claim uniqueness. As usual we require even a member paired with itself to intersect; allowing the singleton family consisting of the empty set would not change the maximum.

The Lean 4 theorem `PetrTemperateIntersecting.unrestricted_weighted_exact` in [PetrWeightedFinal.lean](../../lean/Conjectures/PetrWeightedFinal.lean) gives both the upper bound and attainment. It imports the same definitions and lightning construction as the [upper-half result](../../lean/Conjectures/PetrTemperateIntersecting.lean). Neither proof requires a search. In §3 we use a conditional probability to present the high-rank estimate; [PetrHigh.lean](../../lean/Conjectures/PetrHigh.lean) instead constructs a weight from a positive part, supported below high members, with the same bounds and incidence identities.

The difficulty with smaller members is that a missing $(k+1)$-set cannot be used twice: it may be absent only because its complement is a member. We treat such absences separately. A quadratic estimate on a completed middle layer leaves a remainder measuring the energy of its non-affine part. The essential step is to bound the cost of the missing sets by this remainder and the complementary pairs with **both** sides absent.

## 1. Filling and notation

Given any intersecting temperate family, choose an intersecting temperate family $F$ of the same cardinality maximizing the sum of its members’ sizes. All intervals between comparable members are full. Indeed, if $C\subsetneq B\subsetneq A$ with $A,C$ present, $|B|=|A|-1$ and $B$ absent, replace $C$ by $B$. The new member has at most $|A|-1$ proper submembers by temperance of $A$, and any other member gaining $B$ loses $C$. Intersection is preserved. This contradicts maximality of the sum of sizes and proves the top step, hence the assertion by iteration.

Put $N_j=\binom{2k}{j}$, $N=N_k$, $n=N_{k+1}$, $t=k+2$, $r=k-1$, $H=\binom{k+1}{2}$ and $\lambda=1-6/k$. Write $F_j$ for the $j$-th layer. Call members of size $k-1$ *lows*, and those of size at most $k-2$ *deep*. Let $D$ consist of all $k$-sets containing any member, and write $d(A)$ for their number inside $A$. Then $D$ is intersecting, so $|D|\le N/2$. Below any member, its $k$-subsets in $D$ are actual members by filling.

A *face* is a $(k+1)$-set. It is selected if present, forced if its complement is a low, and free if neither it nor its complement is present. Among free faces count $e_0$ containing some member, $e_1$ containing none, and put $e=e_0+e_1$. With $G=D\setminus F_k$,

$$
 |F|=|D|+n-e+|F_{\ge t}|+|F_{\mathrm{deep}}|-|G|. \tag{1}
$$

On a face $Y$ put $z_Y=d(Y)$, and let $l_Y$ count lows inside. Encode these lows by their omitted pairs, a graph on $Y$. Every incident vertex $a$ satisfies $Y-a\in D$. Hence $l_Y\le\binom{z_Y}{2}$, and $z_Y+l_Y\le k+1$ on selected faces. Put $L_2=\sum l_Y$ over selected faces with $l_Y\ge2$.

## 2. Energy in the middle layer

Use counting inner products. Let $P$ be the orthogonal projection of $1_D$ onto the span of constants and point indicators. Write $P(K)=m+\sum_{i\in K} b_i$ with $m=|D|/N$ and $\sum b_i=0$. By sampling a uniform $k$-set,

$$
 \frac{k}{2(2k-1)}\sum_i b_i^2=\mathrm{Var}(P)\le m(1-m)\le\tfrac14,
 \qquad \sum_i b_i^2\le1.
$$

Put $g=1_D-P$. Write $V$ for the sum of $(g(K)-g(K'))^2$ over unordered pairs of $k$-sets differing by a single exchange. For $|T|=t$ put $p(T)=(1-d(T)/H)^2$. We claim

$$
 |D|+\sum_T p(T)\le L_k-n-.99 V/k^2. \tag{2}
$$

Here and below decimals are exact rationals. Let $U_j$ take a function on $j$-sets to its subset sums on $(j+1)$-sets. Counting exchanges gives

$$
 U_j^* U_j=U_{j-1}U_{j-1}^*+(2k-2j)I.
$$

Put $B=U_k^*U_k$, $R=k(k+1)$, $s=k(k-1)$ and $\mu=(k-1)(k-2)$. The diagonal of $B$ is $k$ and off the diagonal it is the adjacency matrix. Thus $V=\langle g,(RI-B)g\rangle$, and by counting neighbors $B$ acts by $R$ on constants and $s$ on centered point indicators. Also $U_{k+1}U_k1_D=2d$ on $t$-sets, so

$$
 4\sum_T d(T)^2=\langle 1_D,B(B-2I)1_D\rangle .
$$

On vectors perpendicular to the affine span at rank $j$ one has $\|U_j v\|^2\le(j-1)(2k-j-2)\|v\|^2$ for $1\le j\le k$. Indeed both incidence maps preserve the affine spans by counting, and thus also their orthogonal complements. At rank 1 the complement is zero. At each step the bound on $U_{j-1}$ gives the same squared-norm bound on its adjoint by Cauchy, and the commutator adds $2k-2j$. In particular $\|Bg\|^2\le\mu\langle g,Bg\rangle$. Since $s(s-2)\ge R(\mu-2)$, the contribution of $g$ to the last display is at most $s(s-2)\|g\|^2-(\mu-2)V$. Adding the two affine parts gives

$$
\begin{aligned}
4\sum_T d(T)^2
 &\le [s(s-2)+(R(R-2)-s(s-2))m]|D|-(\mu-2)V\\
 &\le Rs|D|-k(k-3)V .
\end{aligned}
$$

Expand $p$ using $\sum_T d(T)=\binom{k}{2}|D|$ and $Rs=4H\binom{k}{2}$. The left side of (2) is at most $N_t+2|D|/(k+1)-k(k-3)V/(4H^2)$, proving (2) since $N_t+N/(k+1)=L_k-n$.

We also need

$$
 240 L_2\le V. \tag{3}
$$

On a selected face with $l_Y\ge2$ let $z=z_Y$ and $m'=k+1-z$, so $z\ge3$, $m'\ge2$. The $zm'$ exchanges between present and absent $k$-subsets of $Y$ have mean cost at least $(1-\sqrt{1/z+1/m'})^2$: by Cauchy the absolute mean difference of projection coefficients is at most the square root, and we apply Jensen. Also $zm'/l_Y\ge\max(z,2m'/z)$. Here are bounds for their product:

* If $z\le50$, then $m'\ge65487$ and the mean cost is at least $.17$.
* For $50\le z\le4000$, $m'\ge61537$, the mean cost is at least $.73$ and $\max(z,2m'/z)\ge\sqrt{2m'}\ge350$.
* If $z\ge4000$, the mean cost is at least $.08$ and $zm'/l_Y\ge4000$.

Each product is at least $240$. Each exchange has unique union $Y$, proving (3).

## 3. Bounds from the top and the bottom

Take a uniform maximal chain. Let $T,X$ be its $t$-set and face. Let $\mathcal U$ be a hit on any member of size at least $k+3$, and set

$$
 u=n\Pr(\mathcal U),\quad W=n\Pr(\mathcal U,X\in F),\quad
 \tau(T)=\Pr(\mathcal U\mid T).
$$

The following bound is where we need the high ranks. Later we use only the bound, the support property below it, and the two incidence identities in §4.

$$
 |F_{\ge t}|-\sum_T p(T)\le
 \lambda u-2W+\sum_{T\in F_t}(1-\tau(T))\,2d(T)/H. \tag{4}
$$

Give each hit of rank $j\ge t$ weight $N_j$ and subtract $N_t p(T)$. Off $\mathcal U$ use $1-p\le 2d/H$. On $\mathcal U$ condition on the highest hit $A$, of size $a$. Below it the chain is uniform. The highest hit costs at most $N_{k+3}\le\lambda n$. Charge also $2n$ if $X\in F$. After using $-p\le-1+2d/H$, the remaining positive terms cost at most $N_t/a$ per proper submember of $A$:
* For ranks $t\le j<a$ this follows from $N_j/\binom a j\le N_t/a$.
* For rank $k+1$ the cost is $2n/\binom a{k+1}$.
* For rank $k$ the shadow term costs $2N_t\binom t2/(H\binom a k)$ by filling.

The latter two costs divided by $N_t/a$ are maximal at $a=k+3$, where the ratios are $4/(k-1)$ and $12/(k(k+1))$. Temperance allows at most $a$ charges, paid by the term $-N_t$. This proves (4). In particular $0\le\tau\le1$, and if $\tau(T)>0$, every face in $T$ containing a member is selected by filling.

Define $L$ and $M$ by counting pairs $(S,Y)$ with $Y$ free, $S\subset Y$ of size $r$, dividing each count by $H$. For $L$ require $S$ to contain a member but not be a low; for $M$ require $S$ to be a low. Then

$$
 |F_{\mathrm{deep}}|-|G|\le\lambda L+2.1e_0/k+2L_2/H. \tag{5}
$$

To see this take a uniform chain with consecutive ranks $S,C,Y$ of sizes $r,k,k+1$. Weight deep hits by $N_j$ at rank $j$, subtracting $N$ when $C\in G$. If $C\notin D$ there is no hit. If $C\in G$, then $Y$ is free by filling and intersection. Given $S,C,Y$, the expected number of deep hits is at most two and at most one if $S$ is a low: condition on the highest hit up to $S$, of size $a$, and each of its at most $a$ proper nonempty submembers has probability at most $1/a$. Each hit costs at most $N_t$. Thus positive excess can only occur on the pairs counted by $L$, and costs at most $(2N_t-N)L/n\le\lambda L$. The two binomial ratios used here and in (4) follow from $N_{j+1}/N_j=(2k-j)/(j+1)$.

For $C\in F_k$ and $Y$ free, condition only on $C,Y$. Each deep member in $C$ costs at most $N_t/\binom{k}{2}$ since $N_j/\binom{k}{j}$ increases up to $j=k-2$. There are at most $k$, giving a total at most $2N_t e_0/((k-1)n)$. A forced $Y$ contains no member. On selected $Y$ drop the condition on $C$. If there is a deep member, filling implies $l_Y\ge2$. Each deep member now costs at most $N_t/\binom{k+1}{3}$ and there are at most $k+1$. Their sum is at most $2N_t l_Y/H$. This proves (5).

## 4. Paying for missing faces

For every selected $T$ choose $d(T)$ distinct missing faces inside it, possible by filling and temperance. Give each two tokens worth $(1-\tau(T))/H$ apiece, accounting for the sum in (4). A chosen free face is of type $e_1$ by filling.

For a low $S$ call $a\notin S$ a witness if $S+a$ contains another low. Put $w(S)$ equal to the number of witnesses capped at two. For a chosen forced face $X=T-i$, put $S=X^c=T^c+i$. Take $w(S)$ tokens as witness charges and the other $2-w(S)$ as endpoint charges. We first price the free-face and witness charges jointly with $\lambda u$.

Write $a(S)=\sum_{i\in S}\tau(S^c+i)$ for any $r$-set $S$. Since the event above $T$ is independent of the lower chain given $T$,

$$
 \sum_{|X|=k+1} a(X^c)=ru,\qquad
 \sum_{X\in F_{k+1}} a(X^c)=rW .
$$

Distribute $\lambda u$ accordingly. A selected face contributes just its high weight, summing to $\lambda W$. A free face of type $e_0$ contributes zero by the support property in (4). For type $e_1$ we pay at most $\lambda a/r+2(r-a)/H\le\lambda$ per face, where $a=a(X^c)$, since $2r/H\le\lambda$.

For a forced face put $a=a(S)$, $w=w(S)$, and let $J=J(S)$ count selected faces whose unique low is $S$. Among the $H$ faces above $S$, those extending by at least one witness are excluded from $J$. One witness excludes $k$ choices; two exclude $2k-1$. Hence $rw\le H-J$. Its high and witness payments together are at most

$$
 \lambda a/r+(r-a)w/H\le
 \lambda\big((H-J)/H+Ja/(rH)\big)+(1-\lambda)rw/H. \tag{6}
$$

There are three sums to bound. First, $\sum_S(H-J(S))=HM+L_2$ over lows: every face containing a low is selected or free. Second,

$$
 \sum_S J(S)a(S)\le H(rW+e_1). \tag{7}
$$

Indeed fix a selected $Y$ with unique low $S$ and choose $j\in Y\setminus S$. For each $i\in S$ send the term $\tau(T)$, $T=S^c+i$, to the distinct $r$-set $E=S-i+j$ inside $Y$. It is not a low and $E^c+j=T$. If $E^c$ is selected, the term is covered by $a(E)$; otherwise a positive term requires $E^c$ to be free of type $e_1$, and is covered by 1. Each $E$ belongs to just $H$ possible $Y$, yielding (7).

Third,

$$
 \sum_S w(S)\le 10e+6L_2/k. \tag{8}
$$

For a low with at least $k/2$ witnesses, at least $k^2/4$ extensions to a face add a witness. Each free face counts at most $H$ such lows, and selected faces count at most $L_2$ in total. For one to fewer than $k/2$ witnesses, at least $k/2$ extensions add one witness and one nonwitness. In each, the omitted pair has a degree-one endpoint in the low graph: deleting the witness leaves only the original low. Thus each free face counts at most $k+1$ such lows, and selected faces count at most $L_2$ in total. Add both bounds and use $w\le2$.

Put $x=1/k$, $\sigma=L_2/k^2$. By (6)–(8), $1/r\le2.1x$ and $r/H\le2x$, the entire forced-face cost before endpoint charges is at most

$$
 \lambda(M+2\sigma+W+2.1x e_1)+6x(20xe+12\sigma). \tag{9}
$$

## 5. Endpoint charges

For each chosen forced face $T-i$ split the remaining tokens evenly between the $d=d(T)$ members $K\in D$ in $T$. Fix one such $K$, write $T=K+a+b$, and note $i\in K$ since $K$ meets $S=T^c+i$. Put $Z=K^c+i$, so $S=Z-a-b$. In the graph of lows on $Z$ the edge $ab$ has at least $2-w(S)$ degree-one endpoints: if $a$ has degree greater than one then $b$ is a witness, and conversely with the roles exchanged. Count **all** degree-one endpoints, each at price $1/(Hd)$, dropping the factor $1-\tau(T)$. For fixed $K,i$ each counted endpoint determines its unique incident edge and hence $T$; also $Z-a\in D$ for any counted endpoint $a$.

The face $Z$ contains a low, so is selected or free of type $e_0$. On a free $Z$ mark all points $i$ with $(Z-i)^c\in D$ and let $m$ count marks. Every low edge avoids every mark by intersection. Each mark determines $K$; hence at most $m(k+1-m)$ charges occur. Let $Q$ sum $m(k+1-m)/H$ over these free hit faces. Then

$$
 Q\le .51e,\qquad L+M+Q\le e_0. \tag{10}
$$

Indeed the first follows by maximizing a quadratic. For the second, each omitted pair comprising a mark and a nonmark gives an $r$-subset of $Z$ disjoint from a member of $D$, hence containing no member and counted in neither $L$ nor $M$.

It remains to pay for selected $Z$. Let $c_K$ be the sum of $1/d$ per such endpoint at $K$. We prove

$$
 2\sum_{K\in D} c_K\le .962 V. \tag{11}
$$

For fixed $K,i$, the raw count before division by $d$ is at most $\min(z_Z,2l_Z)\le 2(k+1)/3$, by the unique-endpoint observation and temperance. Thus the raw count per $K$ is at most $.67 k^2$. For fixed $T,K$ the cost after division by $d$ is at most two, by the choice of exactly $d$ missing faces.

For $a\notin K$ put $z_a=d(K+a)$ and let $q$ count rows with $z_a\le(k+1)/2$. Every selected $T=K+a+b$ uses two such rows. Indeed $z_a\le d(T)$, and the $z_a$ middle sets inside $K+a$ force $K+a$ and $z_a$ distinct further faces inside $T$ by filling, so $z_a+1+d(T)\le k+2$. In particular $c_K\le q(q-1)$.

Call a row *tiny* if $z_a\le2$. Let $h$ count these rows and let $R$ count pairs $(a,i)$ with $a\notin K$, $i\in K$, $(K-i+a)^c\in D$. Every raw endpoint has a distinct such label since $Z-a=(K-i+a)^c$. Write $C=c_K$ and let $s$ be the part of $C$ from $d(T)\le2$. Then

$$
 s\le\min(h^2,.67k^2,R),\qquad 3C\le2s+R .
$$

Indeed both extending rows of a top of divisor at most two are tiny, and the remaining tops receive the discount $1/d\le1/3$. Put $S=kh+.925R$. We claim

$$
 2C\le .935 S,\qquad 2C\le .73 S\quad\text{if }h\le k/2 . \tag{12}
$$

Use $s\le.82kh$ by splitting at $h=.82k$, or $s\le.5kh$ in the second case. For $(u,t)=(.935,.82)$ or $(.73,.5)$ the inequalities $(2-.925u)t\le u$ and $.925u\ge2/3$ give (12) from $s\le tkh$ and $s\le R$.

Allocate a budget $E_K$ of gradient energy to $K$:

* $.075$ of each primary exchange $K\to K-i+a$ in an eligible row with absent destination;
* $.925$ of each such primary exchange in a tiny row, and $.925$ of each mirror exchange $(K-i+a)^c\to K^c$ counted by $R$ for which $z_{K^c+i}>2$.

All exchanges go from present to absent by intersection. Each group separately uses any edge at most once over all $K$: a primary recovers $K$ from its source and a mirror from its target, and in the second group their unions are separated by the threshold on $z$. Thus $\sum E_K\le V$.

We show $2C\le .962 E_K$. For $q<2$ this is immediate. For $2\le q\le620$ choose a uniform eligible row and a uniform absent destination within it (at least $k/2$ choices). The absolute mean projection difference is at most $1/\sqrt q+\sqrt{2/k}$ by Cauchy. By Jensen the eligible primary cost alone is at least $kq/2$ times $.08$ for $q<20$, or times $.59$ for $q\ge20$. Even its $.075$ share suffices since $2q^2\le .962\cdot.075\cdot(kq/2)$ times the respective factor.

For $q\ge620$ the total allocated edge weight is at least $S+.0375k(q-h)-3k$: each tiny row has at least $k-1$ primary exchanges, other eligible rows at least $k/2$, and at most two mirrors per $i$ are lost. The weighted sum of squared coefficient differences is at most $4k$, since each class costs at most $\sum_{a\notin K,i\in K}2(b_a^2+b_i^2)\le2k$. Apply $(1-v)^2\ge(1-\epsilon)-(1/\epsilon-1)v^2$ to each exchange.

* If $h\ge k/2$, take $\epsilon=.02$, obtaining $E_K\ge.98 S-199k$. Here $(.962\cdot.98-.935)S\ge.962\cdot199k$ by $S\ge k^2/2$.
* Otherwise take $\epsilon=.20$. Then $E_K\ge.80S+.03k(q-h)-18.4k$. Since $S\ge kh$, the margin $(.962\cdot.80-.73)S+.962\cdot.03k(q-h)$ is at least $.962\cdot.03kq\ge.962\cdot18.4k$.

Thus (12) gives the desired bound. Summing proves (11). The formal proof uses the same weighted exchanges with a slightly different subdivision of the numerical cases.

## 6. Conclusion

Write $v=V/k^2$. From (11) and $H\ge k^2/2$ the selected endpoint payment is at most $.962v$. Add (4) and (5), using the selected and free face prices $\lambda W+\lambda e_1$, the forced price (9), and $Q$ for the remaining free endpoints. The coefficient of $W$ is $2\lambda-2\le0$. Split $Q=\lambda Q+6xQ$ and apply (10). The total right side is at most

$$
 (\lambda+2.1x+6x\cdot.51+120x^2)e
 +(2\lambda+4+72x)\sigma+.962v\le e+.99v,
$$

where the last inequality uses (3). By (1) and (2) we obtain $|F|\le L_k$, as claimed.

---

## Earlier bounds and small dimensions

We give the earlier arguments independently here, restarting notation and equation numbers.

Let $n=2k$ and $N_j=\binom{n}{j}$. A family is **temperate** if each member $A$ contains at most $|A|$ other members. [Petr and Turek, Conjecture 1.7](https://arxiv.org/abs/2406.18437v2) ask whether the largest intersecting temperate family has size

$$
L_k=\tfrac12N_k+N_{k+1}+\binom{2k-1}{k+2}.
$$

**Theorem.** If every member has size **at least** $k$, the maximum is $L_k$, for every $k\ge2$. In fact, the upper bound only needs temperance and the condition that at most half the $k$-sets are used. With **no restriction on member sizes**, the exact maxima for $k=2,3,4$ are $7,26,98$. The same upper bound holds if at most one member lies below rank $k$ (see the deficit estimate below).

[Williams](https://arxiv.org/abs/2609.24747) studied ranks $k,k+1,k+2$. The point of the upper-half argument below is that the same quadratic in the $k$-shadow still pays for **all** larger ranks, not just rank $k+2$.

## The construction

Take the $k$-sets containing a fixed point, every $(k+1)$-set, and the $(k+2)$-sets omitting the point. Complementation bisects the middle layer. Two middle-layer members meet at the point; all other pairs meet by their sizes. Any proper inclusion between members has rank difference one: a bottom member cannot lie in a top member. Thus each $A$ contains at most its $|A|$ immediate predecessors. This gives $L_k$.

## A bound for the entire upper tail

Write $F_j$ for the part of the family $F$ in layer $j$. Suppose $k\ge3$ and $F$ has no members smaller than $k$. Put $t=k+2$, $h=\binom{k+1}{2}$, and for every $t$-set $T$ put

$$
m(T)=|\{D\in F_k:D\subseteq T\}|,\qquad p(T)=(1-m(T)/h)^2.
$$

We first show

$$
\sum_{j\ge t}|F_j|\ \le\ N_{k+1}-|F_{k+1}|+\sum_{|T|=t}p(T). \tag{1}
$$

Take a uniformly random maximal chain, with $C_j$ its $j$-set. Let $X=\sum_{j\ge t}N_j\mathbf1_{C_j\in F}$ and $Y=N_{k+1}\mathbf1_{C_{k+1}\notin F}+N_t p(C_t)$. Their expectations are the two sides of (1). Condition on the **largest** member $A$ of $F$ on the chain. Given $A$, the chain below it is uniform in its subsets: the condition excluding larger members uses only the chain above $A$. If there is no such $A$, or $a=|A|<t$, then $X=0$.

If $a=t$, then $X=N_t$. At least $m(A)$ of its $t$ immediate predecessors are missing from $F$ by temperance. Their contribution to the conditional mean of $Y$ is at least $N_{k+1}m(A)/t=N_t m(A)/(k-1)$. This suffices because $1-p(A)\le2m(A)/h\le m(A)/(k-1)$.

Now let $a\ge t+1$. Replace $p(C_t)$ by its lower bound $1-2m(C_t)/h$. Relative to the budget $N_{k+1}+N_t$, the conditional inequality $\mathbb E[X\mid A]\le\mathbb E[Y\mid A]$ will follow if we can pay $N_a$ for $A$ itself and the following charge per strict member $D\subset A$, where $d=|D|$:

$$
\begin{cases}
N_d/\binom ad,& d\ge t,\\
N_{k+1}/\binom a{k+1},& d=k+1,\\
2N_t(t/k)/\binom ak,& d=k.
\end{cases}
$$

The last charge uses $\Pr(D\subset C_t\mid A)=\binom tk/\binom ak$ and $\binom tk/h=t/k$. Each charge is at most $N_t/a$:

* For $t\le d<a$, $N_d/\binom ad$ increases weakly with $d$, so it is at most $N_{a-1}/a\le N_t/a$.
* For the other two charges, $a/\binom aj=j/\binom{a-1}{j-1}$ decreases weakly with $a$, so evaluate at $a=k+3$. After multiplication by $a/N_t$ the two bounds are respectively $2/(k-1)$ and $12/[k(k+1)]$, both at most one.

There are at most $a$ strict members, and $N_a\le N_{k+1}$. This proves (1).

## The quadratic average

For a function $f$ on $j$-sets let $(P_j f)(B)$ be its average over the immediate predecessors of a $(j+1)$-set $B$. Use the uniform probability inner product on each layer. For a mean-zero $f$,

$$
\|P_j f\|_2^2\le\frac{j(n-j-1)}{(j+1)(n-j)}\,\|f\|_2^2\qquad(0\le j<n). \tag{2}
$$

Here is a proof to specify the normalization. The adjoint averages over immediate successors. On layer $j\ge1$, counting single replacements gives

$$
(j+1)(n-j)P_j^*P_j
=j(n-j+1)P_{j-1}P_{j-1}^*+(n-2j)I .
$$

The nondiagonal terms on both sides replace one point by another once; the diagonal counts on the left and in the first term on the right are $n-j$ and $j$. The centered spaces are preserved by both averages. At $j=0$ there is no nonzero centered function. Induct using the identity: on centered functions the adjoint has the same operator norm as $P_{j-1}$, so the numerator bounding the squared norm at step $j$ is $(j-1)(n-j)+(n-2j)=j(n-j-1)$. This proves (2).

Write $\alpha=|F_k|/N_k\le1/2$ (in the intersecting case, use complementary pairs). Apply (2) twice to $\mathbf1_{F_k}-\alpha$. Its two-step average at $T$ is $m(T)/\binom tk-\alpha$, and the contraction factors telescope to $(k-2)/(k+2)$. Therefore

$$
\mathbb E_T p(T)
\le (1-(t/k)\alpha)^2+(t/k)^2\frac{k-2}{k+2}\,\alpha(1-\alpha)=:Q(\alpha).
$$

By (1), $|F|\le N_{k+1}+\alpha N_k+N_t Q(\alpha)$. The last two terms form a convex quadratic, so check its endpoints. At $\alpha=1/2$, $Q(\alpha)=(k-2)/(2k)$, giving exactly $L_k$ since $N_t(k-2)/(2k)=\binom{2k-1}{t}$. At $\alpha=0$, $Q(0)=1$ and $(t/k)N_t=[(k-1)/(k+1)]N_k\le N_k$, so the bound is no larger. It is important to keep the $\alpha N_k$ term when checking this endpoint. For $k=2$ the unrestricted bound follows below (or, under the middle-layer cap alone, the full set permits at most five members and otherwise there are at most three $2$-sets and four $3$-sets).

## What a missing face is worth

For $k\ge3$ set

$$
c=\max\left\{\frac{2(k-1)}h,\,\frac{N_{k+3}}{N_{k+1}}\right\}<1.
$$

In (1) one can multiply the term $N_{k+1}-|F_{k+1}|$ by $c$. Indeed at $a=t$ the proof only needs $c/(k-1)\ge 2/h$. At $a>t$, pay $N_a$ from $cN_{k+1}$ and the strict-member charges from $N_t$ as before (the charge at $d=k+1$ only decreases). Thus an arbitrary intersecting temperate family, with $\ell$ members below $k$ and $D=N_{k+1}-|F_{k+1}|$, satisfies

$$
|F|\le L_k+\ell-(1-c)D. \tag{3}
$$

Apply the strengthened estimate to its upper half and then put the $\ell$ members back. If $\ell=1$, intersection forces $D\ge1$, so integrality gives $|F|\le L_k$.

In the four ranks $k-1,\ldots,k+2$ there is also a uniform error bound of order $N_k/k^2$, rather than order $N_k/k$. Since there is no $a>t$, use $c_0=2(k-1)/h$ instead of $c$. Put $e=D-\ell\ge0$, the number of unrepresented complementary $(k-1,k+1)$ pairs. Count incidences from the $\ell$ low sets to all their $(k+1)$-supersets. A missing $(k+1)$-set whose complement is selected receives **no** incidences, a selected $(k+1)$-set receives at most $k+1$, and every other one receives at most $h$. Consequently

$$
h\ell\le(k+1)|F_{k+1}|+he,\qquad e\ge\max\{0,\ell-2N_{k+1}/k\}.
$$

By (3) the excess above $L_k$ is at most $c_0\ell-(1-c_0)e$. For $k\ge6$ we have $c_0\le1/2$. Below $\ell=2N_{k+1}/k$ use $e\ge0$; above it the resulting affine upper bound has slope $2c_0-1\le0$. In both cases

$$
|F|\le L_k+\frac{8(k-1)}{k^2(k+1)}\,N_{k+1}.
$$

This is an additive estimate, not sharp optimality in all four ranks.

## Exact unrestricted checks

Run `python3 verify.py` from this directory. Only the Python standard library is needed. The following reductions specify why its finite search is exhaustive.

* If the full set is present, the total size is at most $n+1$. If a singleton is present, all members contain its point. Delete the singleton and strip the point from all remaining members. Each trace of size $a$ has at most $a$ strict trace members inside it, since the original singleton used one of the $a+1$ slots. This is a temperate family on $n-1$ points. Its size is at most the sum of the two largest layers there, by Petr and Turek's Theorem 1.3 (or the weighted-chain argument in the next paragraph with $a$ slots). Adding one gives at most $7,21,71$ for $n=4,6,8$. The empty set is excluded by intersection.
* For $n=4,6$, fix which co-singletons occur. Up to relabelling only their number matters. The remaining ranks $2,\ldots,n-2$ consist of complementary pairs, with at most one side chosen. The checker branches on these choices.

On $[8]$ a $7$-set accounts for at most eight members contained in it. All others contain its omitted point. Strip this point: each trace of size $a$ contains at most $a+1$ strict trace members. Weight a random chain in the seven-dimensional cube by $\binom7j$ at each selected $j$-set. Conditioning on the largest selected trace as in (1), the conditional contribution per strict submember of size $d$ is $\binom7d/\binom ad\le\binom7{a-1}/a$. For $1\le a\le7$ the maximum of $\binom7a+(1+1/a)\binom7{a-1}$ is $315/4$, at $a=4$. (The zero-size case costs at most one.) Thus a $7$-set cannot occur in a family of size $99$.

Only ranks $2$ through $6$ remain. Write $a=|F_4|$, $b=|F_3|+|F_5|$, $c=|F_2|+|F_6|$. Complementation gives $a\le35$ and $b\le56$. The temperate LYM bound gives $a/70+b/56+c/28\le2$: conditional on the largest chain member of size $s$, each of at most $s$ nonempty strict submembers lies on the chain with probability at most $1/s$. If $a+b+c\ge99$, then $c\ge8$ and $2\ge (99+c)/56-a/280$, whence $c\le20$.

Make a graph with one edge $e$ for each occupied $2/6$ pair: colour it blue if $e$ itself occurs, red if its complement occurs. Blue edges intersect pairwise. Every intermediate member $X$ of size $3,4,5$ must meet every blue edge. It costs one slot in each red edge's budget for which $X$ is disjoint from that edge. Each red edge has six slots, less the number of blue edges disjoint from it. For each complementary pair in the intermediate ranks, take the cheaper cost of its allowable orientations; discard pairs with neither orientation allowable. The sum of the $99-c$ cheapest costs cannot exceed the total remaining budget.

The checker generates uncoloured graphs by adding one vertex with every possible neighbourhood, deduplicating by permuting vertices within sorted degree classes. First apply the cost test as though every edge were red: on a legal orientation the cost is unchanged by the blue edges since it must meet them, and the budget can only decrease. Just five graph types survive. After the coloured cost test there are 69 cases. The final branching keeps intersection, each member's strict-subset budget, and the number of remaining usable complementary pairs. If every live pair is needed, its sole surviving orientation, if unique, is forced. Otherwise both decisions on a live set are tried. No case extends to 99. The code also tests a feasible completion and rejects size-preserving corruptions of all three lightning witnesses.

The upper-tail estimate (1) counts **missing** $(k+1)$-sets as available budget. In an unrestricted family such a set can be absent precisely because its $(k-1)$-complement is present. Counting both the budget and that lower member would double-count the same slot. This is why the upper-half proof alone does not give the unrestricted result.

## Formalized scope of the earlier results

[Conjectures.PetrTemperateIntersecting](../../lean/Conjectures/PetrTemperateIntersecting.lean) uses finite sets and the source definitions of intersection and temperance. In the namespace `PetrTemperateIntersecting`:

* `lightning_lower_bound` proves the lower bound for all $k\ge2$. `upper_half_attained` also records that every member of the witness has size at least $k$.
* `upper_half` proves the sharp upper bound when at most one member has size below $k$. `upper_half_cap` gives the bound $L_k+\ell$ under temperance and the middle-layer cap alone; `deficit` gives (3) for $k\ge3$ under these same hypotheses.
* `four_ranks` proves the explicit additive bound above for $k\ge6$.
* `upper_four`, `upper_six` and `upper_eight` give the unrestricted upper bounds $7,26,98$. `small_exact` combines them with attainment for $2\le k\le4$.

The formal proof averages recursively over immediate predecessors (`avg_bound`) and charges the linear term in $m$ directly to the middle layer. It uses unnormalized sums for (2). In this normalization `shadow_energy` gives

$$
4\sum_T m(T)^2\le k^2(k+1)(k-1)|F_k|.
$$

Since $\sum_T m(T)=\binom{k}{2}|F_k|$, this says $\sum_T m(T)^2\le h\sum_T m(T)$. It gives the same linear upper bound as taking the chord between the two endpoints of the quadratic above.

### Small dimensions without search

The Lean proof does not depend on the Python checker. Call a complementary pair **occupied** if either side belongs to $F$. For any occupied pair $\{A,A^c\}$, at most $1+|A|$ members lie inside $A$: use temperance if $A$ occurs, and intersection otherwise. In particular, if the pair of a singleton $\{x\}$ is occupied, at most $n$ members miss $x$.

We may assume the full set is absent, by temperance. Its pair is then unoccupied, since the empty set is excluded by intersection. On four points this leaves just seven pairs.

On six points, a family of size at least $27$ needs at least two occupied singleton pairs, since levels $2,3,4$ give at most $15+10$ members. At least $27-2\cdot6=15$ members contain both points. Among the $16$ sets containing both, only the full set can be absent, so all four co-singletons containing both must occur. This gives a third occupied singleton pair, and hence at most $2^3+3\cdot6=26$ members.

On eight points, an occupied singleton pair gives at most $8+78=86$ members by the seven-point trace bound above: at most eight miss the point and at most $78$ contain it. Otherwise suppose $|F|\ge99$ and let $E$ be the graph of occupied $2/6$ pairs, $c=|E|$. We have $c\ge8$, with at most $c-8$ of the $91$ intermediate pairs unoccupied.

For any $b$ chosen edges of $E$, count complementary pairs in which **each side contains a chosen edge**. An unoccupied such pair must be intermediate: both sides have size at least two, and a side of size two is itself one of the chosen edges. Every occupied such pair contributes a member missing some chosen edge. For each chosen edge, at most seven members lie inside its complement, so there are at most $7b$ occupied pairs of this kind. The total is thus at most $7b+c-8$.

Here are the only counts needed. A cherry consists of two incident edges. Components in the table are vertex-disjoint.

| Pattern | Pairs | Required $c$ |
|---|---:|---:|
| Four edges in a matching | 55 | At least 35 |
| Three edges in a matching | 36 | At least 23 |
| Edge and cherry | 24 | At least 11 |
| Two cherries | 36 | At least 16 |

Indeed, among the $256$ subsets subtract twice the number avoiding all chosen edges and add back the number splitting every chosen edge, then divide by two. The avoidance and splitting counts multiply over components: respectively $3,2$ for an edge, $5,2$ for a cherry and $2,2$ for an isolated point.

No four-edge matching is possible since $c\le28$. For a maximum matching of size $m\le3$, the unmatched points form an independent set. The edges between a single matched pair and the unmatched points form a star if nonempty: two disjoint cross edges would enlarge the matching, and pairwise intersecting edges in a bipartite graph share a vertex. Thus there are at most $8-2m$ cross edges per matched pair. This gives

$$
c\le\binom{2m}{2}+m(8-2m),
$$

ruling out $m=3$ and $m=1$. So $m=2$, $c\le14$, and some cross edge exists. The resulting cherry and disjoint edge force $c\ge11$. Thus at least five cross edges exist, with at most four from each matched pair. We can attach the two matched pairs to distinct unmatched points: otherwise all cross edges would use the same unmatched point, allowing at most four. The resulting disjoint cherries force $c\ge16$, a contradiction.
