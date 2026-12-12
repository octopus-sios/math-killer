# Removing zero digits without changing the period length

**Yes**, for every positive period length. This answers the closing question (§4) of Hyuga Yoshizaki, [*Pre-period independence of periodic integer continued fraction expansions of* $\sqrt m$](https://arxiv.org/abs/2612.09467v1). See [SOURCE.tex](SOURCE.tex) and the [Lean proof](../../lean/Conjectures/YoshizakiNondegeneratePicf.lean) (theorem `Yoshizaki.nondegenerate`).

**Theorem.** Let $m$ be a positive nonsquare integer. If $\sqrt m$ has a periodic integer continued fraction with pre-period length $N$ and period length $\ell$, then

$$
\sqrt m=[b,\overline{a_1,\ldots,a_\ell}]
\qquad\text{with}\qquad b\ge1,\quad a_1\cdots a_\ell\ne0.
$$

Here $N,\ell\ge1$, the original digits can be arbitrary integers, and lengths are as displayed, not necessarily least periods. By moving digits out of the repeating block one at a time and rotating it, we also get non-degenerate expansions for every pre-period length.

The key is to lengthen a short finite fraction **at the front**. The move raises $b$, preserves a bound on the penultimate denominator and leaves the new second digit ready for another move. Together these ensure the last digit required to close the period cannot be zero.

## From a period to a short walk

Write

$$
D(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},
\qquad M(w)=D(w_1)\cdots D(w_k)
$$

for a word $w$, using the identity for the empty word. Regard a primitive column $(p,q)^T$ up to sign as $p/q$, with $\infty=1/0$. Then $M(w)\infty$ is the finite continued fraction, also when a division by zero occurs.

In Lean, `PICF` expresses convergence by splitting the convergents after the pre-period into $\ell$ classes: $n$ full periods and $r$ more digits, $0\le r<\ell$. In each class we require an eventually nonzero denominator and convergence of the real ratios to the specified finite limit. This is equivalent to convergence in the question, since there are finitely many classes and one can take the maximum of their thresholds for any given neighborhood.

Let $B,A$ be the matrices of the given pre-period and period and put $E=BAB^{-1}$. The convergents at whole periods are $E^n B\infty$, so their limit $s=\sqrt m$ is fixed by $E$ by continuity on the real projective line. Since $s$ is irrational and $s^2=m$, equating rational and irrational parts gives

$$
E=\begin{pmatrix}u&mv\\v&u\end{pmatrix},
\qquad d=u^2-mv^2=(-1)^\ell.
$$

Here $v\ne0$, since a scalar matrix would give a constant rational or infinite subsequence. We have $|u|\ge|v|$ since $m\ge2$ and $v^2\ge1$.

For clarity, whenever $x=\pm s$ and $|u+vx|>1$, every primitive column tends projectively to $x$ under powers of $E$. Indeed, $p-xq$ is multiplied by $u-vx$, of modulus less than one. Eventually $|p-xq|<1$, forcing $q\ne0$ by primitivity, and $|p/q-x|\le |p-xq|$. Thus $u,v$ cannot have opposite signs (take $x=-s$). Negating $E$ if needed, take $u\ge v>0$.

Join two columns by a Farey edge if the absolute determinant is one. Unimodular matrices preserve these edges. Successive convergents are adjacent, so there is an $\ell$-edge walk from $B\infty$ to $EB\infty$.

**Short-walk lemma.** There is a walk of length at most $\ell$ from $\infty$ to $E\infty=u/v$.

This is the reduction in Yoshizaki's proof of Theorem 1.2. We give a finite argument. If $u=v$, then $v=1$ by primitivity, so assume $u>v$. Among vertices $X=(p,q)^T$ admitting an $\ell$-edge walk to $EX$, minimize $|q|$. If $q=0$ we are done. The same kind of walk starts at $Z=E^{-1}X$ and at $W=EX$, by applying $E^{-1}$ and $E$. Hence $|q_Z|,|q_W|\ge |q|$. Now

$$
v(p_Z+q_Z)=q-(u-v)q_Z,\qquad
v(p_W+q_W)=(u+v)q_W-dq.
$$

Dividing by the respective denominators gives $Z\le -1\le W$. No Farey edge between finite vertices straddles an integer strictly: with positive denominators the determinant would have modulus at least the sum of those denominators. Thus one of the walks $Z\to X$ or $X\to W$ visits $\infty$ or $-1$. At any vertex $Y$ along a walk from $T$ to $ET$, follow its remaining edges, then the $E$-image of the removed initial edges. This gives an $\ell$-edge walk from $Y$ to $EY$. A visit to $\infty$ therefore suffices.

Otherwise we have such a walk from $-1$ to $E(-1)=(mv-u)/(u-v)\ge1$, since $v(mv-2u+v)=(u-v)^2-d\ge0$. If it does not visit $\infty$, it visits $1$ after at least two edges ($-1$ and $1$ are not adjacent). Use $\infty\to1$, the remaining segment to $E(-1)$ and the edge $E(-1)\to E\infty$. This proves the lemma.

## Large digits and front padding

Take a shortest walk from $\infty$ to $u/v$, of length $r\le\ell$. Read it as a word $(b,t)$ of length $r$: the first neighbor is an integer $b$; applying $D(b)^{-1}$ to the remaining walk starts it again at $\infty$, and we iterate. Every digit in the tail $t$ has modulus at least two. Indeed, after undoing the prefix before any two consecutive digits $c,a$, the two edges go from $\infty$ to $D(c)D(a)\infty$, represented by $(ca+1,a)^T$. For $|a|\le1$ this needs at most one edge.

Write

$$
M(t)=\begin{pmatrix}P&R\\Q&S\end{pmatrix}.
$$

Then $|Q|<|P|$: this holds for the empty word and is preserved on prepending $a$ since $|aP+Q|>|P|$ for $|a|\ge2$. Reversing the tail transposes its matrix, so $|R|<|P|$ as well. Since $u/v=b+Q/P\ge1$, the integer $b$ is positive.

We maintain $b\ge1$, $|R|\le|P|$, no zeros in $t$, and a first digit different from $1$ if $t$ is nonempty. To increase the length by one, use

$$
(b,a,w)\longmapsto(b+1,-1,1-a,-w),
\qquad
(b)\longmapsto(b+1,-1),
$$

where $-w$ negates every digit. No new tail digit vanishes. For the first move the new tail matrix is, up to overall sign,

$$
\begin{pmatrix}P&-R\\Q-P&R-S\end{pmatrix}.
$$

Indeed $M(-w)=(-1)^{|w|}J M(w)J$ with $J=\operatorname{diag}(1,-1)$, and the formula follows by multiplication. Thus $b+Q/P$ and the bound are preserved. For the second move the value is still $b$ and the bound holds with equality. Both moves put $-1$ first in the new tail. Iterate to length exactly $\ell$.

## Closing the period

Let $F=D(b)M(t)$ be the resulting word matrix. Its first column is $(u,v)^T$ up to sign, so choose the overall sign of $E$ to make the columns agree. The matrix

$$
T=F^{-1}E D(b)
$$

has second column $(1,0)^T$ and determinant $-1$ since $\det F=\det E=(-1)^\ell$. Thus $T=D(c)$ for some integer $c$. If $c=0$, comparing the bottom entries of the first columns in $F D(c)=E D(b)$ gives

$$
|R|=|vb+u|>v=|P|,
$$

a contradiction (here $u,v$ still denote the positive values). Therefore the period $(t,c)$ has no zero.

Finally $D(b)M(t,c)=E D(b)$. Each residue class of convergents beyond $b$ is therefore obtained by applying $E^n$ to a fixed primitive column. All these subsequences converge to $\sqrt m$ by the contraction above, unchanged by the overall sign. This proves convergence of the whole continued fraction and completes the proof.
