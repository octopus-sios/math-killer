# Simultaneous jumps of twelve: restrictions on even solutions and the squarefree triple

[McCranie's conjecture](https://oeis.org/A056777), as stated by [Blume and Mayle](https://arxiv.org/abs/2612.11267v1), says that every positive composite $n$ satisfying

$$
\varphi(n+12)=\varphi(n)+12,\qquad \sigma(n+12)=\sigma(n)+12
$$

is $p(p+8)$ with $p,p+2,p+6,p+8$ prime. Here $\varphi$ is Euler's totient and $\sigma$ sums all positive divisors.

**Theorem.** Suppose $n>3$ satisfies both jumps.

* Neither member is divisible by three.
* If $n$ is even, then $n\equiv 2\pmod{12}$. Write $n=2u$ and $n+12=2v$. Each of $u,v$ is a product of two coprime integers greater than one, at least one of which is composite. Moreover, one of $u,v$ is $p^i q^j$ with $p,q$ distinct primes both $3\bmod 4$, $i,j\ge1$ and $i+j\ge3$.
* In **either** parity, neither odd part can be a product of three distinct primes, **regardless of the factorization of its partner**. In particular, if $n$ is even, any squarefree member of the pair must have at least five distinct prime factors.
* If $n$ is even, **at least one member has five or more prime factors counted with multiplicity**.

[Blume and Mayle](https://arxiv.org/abs/2612.11267v1) settled the case of two squarefree members. [Yi Yu, Theorem 1](https://zenodo.org/records/24770888) excluded three for odd solutions, settled the odd case with at most three prime factors counting multiplicity **on each side**, and reduced an odd squarefree triple to one possible type of partner. In the triple case Yu left the partner $p q^{2v}$ with $p<q$ and $v\ge2$. We use Yu's product estimates and strengthen the triple bound to allow the unequal jumps after removing two. An integer gap then eliminates the remaining shape. The proof below does not assume these earlier results.

The general conjecture remains open. In particular, we do not rule out even solutions of the specified shape, or handle unrestricted odd pairs with neither member squarefree.

## Two estimates

Put $D(x)=x-\varphi(x)$, $E(x)=\sigma(x)+\varphi(x)-2x$ and $F(x)=x^2-\varphi(x)\sigma(x)$. For $x>1$ we have

$$
E(x)\ge0,\quad F(x)\ge1,\qquad
D(p^{i+1})=F(p^{i+1})=p^i
$$

for any prime $p$ and $i\ge0$. Indeed the prime-power results follow by geometric summation. The product bound is preserved by coprime multiplication, and so is the sum bound, by

$$
E(ab)=\sigma(a) E(b)+b E(a)+D(b)(\sigma(a)-\varphi(a))\qquad ((a,b)=1).
$$

At $1$ both $E$ and $F$ vanish. If $x$ is odd and $4\nmid\varphi(x)$, either $x=1$ or $x$ is a prime power, since otherwise two odd coprime factors greater than one each contribute an even totient. In particular if also $3\nmid x$, then $5\varphi(x)\ge4x$.

Here is a useful stronger bound. Suppose $(m,6)=1$ and $m=ab$ with $a,b>1$ coprime and $a$ composite. Then

$$
E(m)\ge10,\quad F(m)>4m+6,\quad F(m)>5m\ \text{if }m\ge2000.
$$

Indeed $D(a),F(a)\ge5$, and $F(a)\ge7$ unless $a=25$. This follows from the power formula, or by writing $a=rs$ with $r,s\ge5$ coprime, giving $D(a)\ge r$ and $F(a)\ge r^2$. Since $\sigma(a)-\varphi(a)\ge2D(a)$ and $D(b)\ge1$, the formula for $E(ab)$ gives the first assertion. As $F(b)\ge1$,

$$
F(m)\ge a^2+F(a)(b^2-1).
$$

With $F(a)\ge5$, subtracting $4ab$ leaves at least $(a-2b)^2+b^2-5>6$. With $F(a)\ge7$, subtracting $5ab$ leaves at least $(a-5b/2)^2+3b^2/4-7>0$. If $a=25$ and $m\ge2000$, then $b\ge80$ and $F(m)\ge5b^2>5m$. A number greater than one with no such splitting is either a prime power or a product of two distinct primes, the latter having $E=2$.

## Excluding multiples of four

Suppose $4\mid n$. The small cases $4\le n\le196$ with $4\mid n$ are checked directly in Lean. Otherwise name the two numbers $H,L$ so that $8\mid H$ and $L=4l$ with $l$ odd, $l>48$.

Write $H=8\cdot 2^j h$ with $h$ odd. Then $8\mid\varphi(H)$ (if $j=0$ then $h>1$). Since $\sigma(8\cdot 2^j)\ge15\cdot 2^j$ and $\sigma(h)+\varphi(h)\ge2h$,

$$
15H\le4\sigma(H)+15\varphi(H).
$$

Passing to $L$ costs at most $48$ because both functions jump by the same amount as the argument. Hence

$$
60l\le28\sigma(l)+30\varphi(l)+48.
$$

Also $4\nmid\varphi(l)$ since $\varphi(L)=2\varphi(l)$ is not divisible by eight. Thus $l=p^{i+1}$. If $p\ge5$, then $D(l)\le l/5$ and $\sigma(l)\le l+5D(l)/4$ by geometric summation. Substitution gives $2l\le5D(l)+48$, impossible.

For $p=3$, $3\nmid\sigma(L)$, hence $3\nmid\sigma(H)$. Thus $j\ne0$ since $\sigma(8)=15$. But $3\mid H$, so $3\mid h$ and $16$ divides both $H$ and $\varphi(H)$. This contradicts $H-3\varphi(H)=\pm24$, obtained from $L=3\varphi(L)$.

## Excluding three in both parities

For the even case write $n=2u$, $n+12=2v$, so $u,v$ are odd and the jumps in the argument, totient and divisor sum become $(6,12,4)$ by multiplicativity. For the odd case use $(u,v)=(n,n+12)$ and $(12,12,12)$.

Suppose $3\mid u$. First suppose just one of $u,v$ is divisible by nine. Call it $3t$, and the other $3l$. Write $t=3^i h$ with $i\ge1$, $3\nmid h$, and put $x=3^i\varphi(h)$. Then

$$
\varphi(3t)=2x,\qquad 3\sigma(3t)\ge26t-13x
$$

by $3\sigma(3^{i+1})\ge13\cdot3^i$ and $E(h)\ge0$. Meanwhile $\varphi(3l)=2\varphi(l)$, $\sigma(3l)=4\sigma(l)$. Since $x$ and $\varphi(l)$ differ by six, at least one is not divisible by four. Thus $5x\ge4t$ or $5\varphi(l)\ge4l$.

* If $t<l$, then $x=\varphi(l)-6$, so $5\varphi(l)\ge4l$ in either case. Substituting $t=l-2$ or $l-4$ gives $26l+C\le12\sigma(l)+13\varphi(l)$ with $C=38$ or $10$ respectively. Multiplying by $\varphi(l)$ and using $\sigma(l)\varphi(l)\le l^2$ gives $l^2+C\varphi(l)\le13D(l)^2$, impossible since $D(l)\le l/5$.
* If $t>l$, then $x=\varphi(l)+6$. Now $5D(l)\le l+22$ and $26l\le12\sigma(l)+13\varphi(l)+38$. The same multiplication gives $l^2\le13D(l)^2+38l$. Hence $25l^2\le13(l+22)^2+950l$, giving $l\le130$. With $t=l+2$ one needs $l=6k+1$ for $0\le k\le21$, and with $t=l+4$ one needs $l=6k+5$ for $0\le k\le20$. Direct evaluation excludes all of them.

In the remaining case $u=3k$, $v=3l$ with $(kl,6)=1$. Now

$$
(l-k,\varphi(l)-\varphi(k),\sigma(l)-\sigma(k))=(2,6,1)\quad\text{or}\quad (4,6,3).
$$

Here $k>1$ by $l\ne3$ in the first case and $n>3$ in the second. At least one number must be a prime power, since the totients cannot both be divisible by four. It cannot be $k$: otherwise $F(k)=D(k)$ and expansion gives

$$
F(l)=D(k)+2(l-k)k-(l-k-1)\varphi(k)-6\sigma(k)-2<0,
$$

using $\sigma(k)\ge k+D(k)$.

Thus $l=p^{i+1}$ and $4\mid\varphi(k)$, so $p\ne5$, giving $p\ge7$. Expanding in reverse,

$$
F(k)=6\sigma(l)-(l-k+1)l-(l-k-2)D(l)-2\le4k+6,
$$

since $\sigma(l)\le7l/6$. The stronger bound therefore forces $k$ to be a product of two distinct primes, so $E(k)=2$ and $E(l)=5$ or $3$. Geometric summation gives $p^i=1+(p-1)E(l)$, impossible for $p\ge7$ (it lies strictly between $1$ and $p^2$ but is not $p$).

## The remaining odd cores in the even case

If $u\equiv2\bmod3$, both $u$ and $v$ have divisor sums divisible by three: each divisor and its complement sum to a multiple of three. This contradicts the jump of four. Thus $u\equiv1\bmod3$, proving $n\equiv2\bmod12$.

As $v=u+6$, $u=1$ would contradict the totient jump. Nor can $u$ be a prime power, since $F(u)=D(u)$ would give $F(v)=13u-5\varphi(u)-12\sigma(u)-12<0$. Hence $4\mid\varphi(u)$ and $4\mid\varphi(v)$.

Suppose $v=p^{i+1}$. Then $p\equiv1\bmod4$, and $E(v)=E(u)+4\ge4$ implies $i\ge2$ by $p^i=1+(p-1)E(v)$. If $p=5$ then $v\equiv1\bmod3$ forces the exponent even, so $\sigma(v)$ is odd, whereas $u\equiv3\bmod4$ forces $\sigma(u)$ even by complementary divisors. Thus $p\ge13$ and $u\ge2191$. Now

$$
F(u)=4v+12(\sigma(v)-v)-3p^i-12\le5u,
$$

using $\sigma(v)\le13v/12$ and $p^i\ge13$. Thus $E(u)=2$ and $E(v)=6$, which would give $p^i=6p-5<p^2$.

Neither core is a prime power. Since $E(v)=E(u)+4$, neither can have $E=2$ (the other excess would be negative or six). The stronger bound forces the claimed splittings. Finally one totient is not divisible by eight; its core has only two distinct prime factors, both $3\bmod4$, by multiplicativity. This proves the stated factorization restrictions.

## Excluding squarefree triples in the odd parts

Use the odd pair $u,v$ from above, so the jumps are $(12,12,12)$ or $(6,12,4)$. Suppose one member is $m=abc$, where $a<b<c$ are primes. By the exclusion of three, $a\ge5$, $b\ge7$, $c\ge11$. Write $A=a+b+c$, $B=ab+bc+ac$, and call the other odd member $T$. Then

$$
M:=D(m)=B-A+1,\qquad E(m)=2A.
$$

Put $d=D(T)$ and $L=E(T)/2$. The jumps imply

$$
|M-d|\le6,\qquad |A-L|\le2.
$$

Also $8$ divides both $\varphi(m)$ and $\sigma(m)$, so $\varphi(T)$ and $\sigma(T)$ are both $4\bmod8$.

### A bound allowing unequal jumps

Let $r=a-1$, $s=b-1$, $w=c-1$, and put $X=r+s+w$, $Y=rs+rw+sw$, $Z=rsw=\varphi(m)$. We have $Z\ge240$ and

$$
M=X+Y+1,\qquad M\ge 6A,\qquad M^2\ge3Z(A+3).
$$

Indeed $Y-5X-17$ is increasing in each variable on $r\ge4,s\ge6,w\ge10$ and positive at the lower corner. Also $Y^2\ge3XZ$ by summing squared differences of $rs,rw,sw$, and $XY\ge9Z$ by Cauchy. Thus $M^2\ge Y^2+2XY\ge3Z(X+6)$.

Now $d\ge6A-6\ge132$ and $L\le d/6+3$. Therefore

$$
8\varphi(T)L\le 8Z(A+3)-8Z+96L
\le \frac83(d+6)^2-8\cdot240+96(d/6+3)
\le 3d^2,
$$

where the last inequality reduces to $d^2-144d+4608\ge0$. This gives the key estimate

$$
F(T)=d^2-2\varphi(T)L\ge d^2/4.
$$

A prime power would have $F(T)=d$, impossible. Thus the totient congruence forces $T=p^{i+1}q^{j+1}$ with $7\le p<q$, both primes $3\bmod4$, and $i,j\ge0$. Set $U=p^i$, $V=q^j$. Multiplicativity gives

$$
d=(p+q-1)UV,\qquad F(T)=UV(p^2U+q^2V-1).
$$

If $i\ge1$ then $F(T)/(UV)^2\le p^2+q^2/p$. But

$$
4p^3+4q^2<p(p+q-1)^2
$$

by substituting $p=7+h$, $q=p+4+s$ and expanding in $h,s\ge0$. This contradicts the key estimate. Hence $i=0$.

Since $p+1$ divides $\sigma(T)$, we have $p\ne7$, so $p\ge11$ and $q\ge19$. Also $j\ne2$, since $\sigma(q^3)=(q+1)(q^2+1)$ is even and $4\mid p+1$. Writing $t=q^j$, we now have

$$
d=(q+p-1)t,\qquad L=t+\frac{(p+1)(t-1)}{2(q-1)}.
$$

Indeed $\sigma(T)=(p+1)(q^2 t-1)/(q-1)$. This excludes $j=0$ as $L\ge A-2$. If $j=1$ then $A\le 3q/2+2$ and $B=M+A-1\ge q^2$. For $q\ge19$ this contradicts $A^2\ge3B$. Hence $t\ge q^3$.

### An integer gap

Put $k=a+b$, $x=q-1$, $y=p+1$, $z=q+p-1$. Then

$$
2xL+y=(2x+y)t,\qquad kc+ab+1=M+k+c.
$$

Since $ab+1\ge k$, $3z\le2(2x+y)$ and $2y\le4x$,

$$
3kc\le3zt+3c+18\le4x(k+c+3)+3c+18.
$$

We have $k\le2c$ and $3c+2\ge k+c+2\ge L\ge t$. Thus $12x+18\le9c$, giving $3kc\le(12x+12)c$ and $k\le4q$. Since $q\ge19$,

$$
c\ge q^3-4q-2\ge4x(4q+3)+18.
$$

Substitution in the same bound on $3kc$ gives $3k\le4x+4=4q$.

Set $K=k-1$, $\delta=M-zt$, $\epsilon=L-k-c$, so $|\delta|\le6$, $|\epsilon|\le2$. Eliminating $c$ yields

$$
\big(K(2x+y)-2xz\big)t
=2x(k^2-ab-1+\delta+K\epsilon)+Ky.
$$

The right side is positive since $k^2>ab+1+6+2K$. Both $2x$ and $y$ are divisible by four; thus the left side is at least $4t\ge4q^3$. Yet the right side is less than

$$
2xk^2+4xk+12x+kq
\le \frac{32}{9}q^3+\frac{28}{9}q^2+12q<4q^3
$$

by $3k\le4q$ and $q\ge19$. This proves the exclusion.

## Multiplicity in the even case

Each odd core of an even pair has at least three prime factors counted with multiplicity. A core with exactly three must now be $pq^2$ for distinct odd primes: the splitting excludes a prime power, and the preceding proof excludes three distinct primes. But

$$
\sigma(pq^2)=(p+1)(q^2+q+1)\equiv p+1\equiv pq^2+1\pmod4.
$$

This cannot hold on both sides since the cores differ by six and their divisor sums by four. Restoring the factor two proves the last assertion.

## Verification

The Lean file proves the restrictions from the two jumps, including the integer gap as a separate theorem. The 49 small multiples of four and 43 mixed-valuation cases use kernel reduction. To check just those cases independently, run `python3 verify.py` in this directory; it compares factor formulas with direct divisor and coprimality counts and tests rejection of a corrupted entry.
