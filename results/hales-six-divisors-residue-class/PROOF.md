# Six positive divisors in a fixed residue class above the cube-root threshold

**Question 3.4.12 of Jonathon Hales's [2025 Ohio State thesis](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1744036466436946&disposition=inline), p. 55, has a negative answer.** There are arbitrarily large positive integers $N$ with at least six distinct positive divisors congruent to $12\bmod S$, where

$$
S>N^{4/11},\qquad \gcd(N,S)=\gcd(12,S)=1.
$$

Since $4/11=1/3+1/33$, this contradicts the proposed eventual bound of five for **every** $0<\epsilon\le 1/33$.

Cohen's six-divisor family has limiting exponent $1/3$ (thesis, p. 54). Hales gives finite six-divisor examples with larger exponents (thesis, Table 3.5) and a seven-divisor family allowing negative signs ([Hales, §4.2](https://arxiv.org/abs/2410.05030)). Here the exponent stays bounded away from $1/3$ for six **positive** divisors. We do not settle whether seven positive divisors are possible for $S^3>N$ (Question 3.4.11), or whether $4/11$ is optimal for six.

## The family

For $t=0,1,2,\ldots$ set $y=12t+15$ and define

$$
\begin{aligned}
B&=y-3,& D&=y^2+y-1, & P&=BD,\\
S&=D(y^2-3y-5)+4y,& N&=D(S+3)(BS+12).
\end{aligned}
$$

Here $S>12$ since $y\ge 15$. For example, $t=0$ gives $(N,S)=(5031965562624,41885)$, with the six divisors

$$
12,\quad 167552,\quad 502632,\quad 8000047,\quad 118115712,\quad 7018083072.
$$

Since $y\equiv 3\bmod 12$, we have $S\equiv 5\bmod 12$. Any common divisor of $D$ and $S$ divides $4y$ and is coprime to $y$, hence divides $4$. As $S$ is odd, $\gcd(D,S)=1$. Now $N\equiv 36D\bmod S$, giving both coprimalities.

## Six divisors

Following the product construction on pp. 61–62 of the thesis, take $4S+12$ and $BS+12$ and multiply them together, dividing by the residue. This gives four divisors

$$
12,\qquad 4S+12,\qquad BS+12,\qquad
\frac{(4S+12)(BS+12)}{12}.
$$

Indeed $B=12(t+1)$, so $BS+12$ is a multiple of $12$ and $N$ is a multiple of $4S+12=4(S+3)$. The last expression equals both $N/(3D)$ and $12+4S((t+1)S+3t+4)$. All four are $12\bmod S$.

To find two more, write $N=(xS+12)(jS+3D)$. By expansion this is equivalent to

$$
(P-xj)S=3D(x-B-4)+12j.
$$

Seek two solutions with $(x,j)=(U,y)$ and $(V,1)$, imposing

$$
P-yU=3,\qquad P-V=3(y+1).
$$

Thus $V=y(U-3)$. Dividing the factorization equation by $3$, we need

$$
\begin{aligned}
S &= D(U-B-4)+4y,\\
(y+1)S &= D(V-B-4)+4.
\end{aligned}
$$

The choice $D=y(y+1)-1$ makes the two equations compatible: subtracting $y+1$ times the first from the second leaves

$$
0=D\bigl(y(B+1)-4-U\bigr).
$$

This explains $B=y-3$: substituting $U=y(B+1)-4$ into $BD-yU=3$ gives $(y-1)B=(y-1)(y-3)$. In particular, with

$$
U=y^2-2y-4,\qquad V=y^3-2y^2-7y,
$$

the first equation for $S$ is exactly its definition and the second follows. Hence $US+12$ and $VS+12$ divide $N$ with complementary factors $yS+3D$ and $S+3D$ respectively.

After subtracting $12$ from each divisor and dividing by $S$, the six coefficients in increasing order are

$$
0<4<B<U<V<4((t+1)S+3t+4).
$$

Indeed $U>B$ and $V=y(U-3)>U$ for $y\ge15$, while $V<P<S$ since $y^2-3y-5>B$. This proves distinctness.

## The strict exponent bound

Using $B\ge12$ and $S>5P$ (since $y^2-3y-5>5B$), we obtain

$$
N=P(S+3)(S+12/B)\le P(S^2+4S+3)<(P+1)S^2.
$$

The key is to place $y-1/2$ between $(P+1)^{1/3}$ and $S/(P+1)$. Indeed,

$$
\begin{aligned}
(y-1/2)^3-(P+1)&=(4y^2+38y-33)/8>0,\\
S-(y-1/2)(P+1)&=(y^3-12y^2-8y+14)/2>0.
\end{aligned}
$$

Hence $(P+1)^4<S^3$, giving $N^4<S^{11}$. In particular the bound is strict for every $t$, not just asymptotic. As $t$ increases, $N$ is unbounded. The degrees of $S$ and $N$ in $t$ are $4$ and $11$, so the limiting exponent is exactly $4/11$.

## Verification

`HalesSix.six_divisors` proves the result for every real exponent at most $4/11$. `HalesSix.counterexamples` specializes to the exponents in the question, and `HalesSix.not_hales_3_4_12` negates the proposed eventual bound. The Lean proof compares coefficients in $t$ for the two polynomial bounds on $N$ and $P+1$. Run `python3 results/hales-six-divisors-residue-class/verify.py` for exact checks at $0\le t\le 10000$ and a test that a corrupted divisor is rejected.
