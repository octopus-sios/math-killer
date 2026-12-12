# The sharp Randić constant for claw-free graphs is $2/9$

**Result.** For every finite simple claw-free graph $G$ without isolated vertices,

$$
R(G)=\sum_{uv\in E(G)}\frac{1}{\sqrt{d_ud_v}}\ \ge\ \frac{2}{9}|V(G)|.
$$

The infimum of $R(G)/|V(G)|$ over connected claw-free graphs of order at least two is exactly $2/9$. This answers the first question of [Ilić, Problem 3.5](https://arxiv.org/abs/2612.04870), improving the upper bound $\sqrt{3}-3/2$ of Remark 3.4(b). The paper defines the indices for graphs without isolates; we exclude $K_1$ accordingly. If one instead defines $R(K_1)=0$ and allows that graph, the infimum is trivially zero. We address only the first question.

The construction iterates the clique partition in Ilić's Construction 3.1. Until the final matching of leaves, successive levels double in population but have rapidly decreasing degrees. This makes the edges between levels inexpensive, while about a third of all vertices are leaves. For the lower bound we show how claw-freeness limits the total contribution of large degree disparities.

## Lower bound

Write $n=|V(G)|$, $N(u)$ for a neighborhood, and

$$
f(t)=(1-\sqrt t)_+^2,\qquad
x_v=\frac1{d_v}\sum_{w\in N(v)} f(d_v/d_w),
$$

where $a_+=\max(0,a)$. Thus $0\le x_v\le1$. An edge contributes to $\sum_v x_v$ only from its lower-degree end, with total contribution $(1/\sqrt{d_v}-1/\sqrt{d_w})^2$. Hence $\sum_v x_v=n-2R(G)$.

We send a charge $Q_v f(d_v/d_u)$ from $v$ to each neighbor $u$. Put

$$
q_v=\begin{cases}1&d_v=1,\\3/(2d_v)&d_v\ge2,\end{cases}
\qquad
c_v=1+d_v(1-x_v),\qquad Q_v=(2q_v-q_v^2 c_v)_+ .
$$

Write $I_u$ for the charge received at $u$; the charge sent is $Q_u d_u x_u$. The point of the quadratic expression for $Q$ is that it both bounds the charge available in a clique and yields a sharp vertex inequality at $x=1/3$.

### Clique inequality

For any clique $L\subseteq N(u)$,

$$
\sum_{v\in L}Q_v\le1.
$$

Discard vertices with $Q_v=0$ from $L$. For distinct $v,w\in L$ assume $d_v\le d_w$ and set $t=d_v/d_w$. Both degrees are at least two, so $q_w=tq_v$. Since $f(t)\le(1-t)^2$ and $f(1/t)=0$,

$$
q_v^2(1-f(t))+q_w^2(1-f(1/t))\ge 2q_vq_w .
$$

Now $c_v=1+\sum_{w\in N(v)}(1-f(d_v/d_w))$. Keep the diagonal $1$ and the nonnegative terms internal to $L$, and sum by pairs. This gives $\sum_{v\in L} q_v^2 c_v\ge(\sum_{v\in L}q_v)^2$. Subtracting from $2\sum_{v\in L}q_v$ proves the assertion, including the singleton case.

### Charge received

Fix $u$ of degree $d$. Two **nonadjacent** neighbors $v,w$ must satisfy $d_v+d_w\ge d$: every other neighbor is adjacent to at least one of them, or there is a claw. Thus $d-2\le(d_v-1)+(d_w-1)$, as both are also adjacent to $u$. In particular, neighbors with $t=d_v/d<1/2$ form a clique. With $m=\min_{v\in N(u)}d_v/d$, these low neighbors send at most $f(m)$ in total, by the clique inequality.

For $t\ge1/2$, use $Q_v\le 3/d_v$ to bound a single charge by

$$
\frac{3f(t)}{td}\le\frac{13}{25d},
\qquad
\frac{3f(t)}{td}\le\frac{9m^2}{4d}\quad\text{if }t\ge1-m .
$$

Indeed $3(1/\sqrt t-1)_+^2\le3(\sqrt2-1)^2<13/25$. For the second estimate, when $t\le1$ write $1/\sqrt t-1=(1-t)/(\sqrt t+t)$ and use $\sqrt t+t\ge6/5$.

For $d\ge3$ we claim $I_u+15/(16d)\le1$. If $m\ge9/25$, the two degree ranges give at most $4/25+13/25$, and $15/(16d)\le5/16$. Otherwise choose $w$ attaining $m$. Every neighbor with $1/2\le t<1-m$ is adjacent to $w$, so there are at most $md$ of them. Using the second estimate on the rest and $1/d\le m$ gives

$$
I_u+\frac{15}{16d}\le
(1-\sqrt m)^2+\frac{13}{25}m+\frac94 m^2+\frac{15}{16}m\le1.
$$

Indeed, $m^2\le(9/25)m$ and $m\le(3/5)\sqrt m$, so the expression in the middle is at most

$$
1-2\sqrt m+\frac{1307}{400}m\le 1.
$$

For $d=2$ each neighbor has $Q_v\le1$ and $t\ge1/2$, giving $I_u\le 8/25$ by $f(t)\le f(9/25)=4/25$. Since $3/(4d)+9/(16d^2)\le15/(16d)$ for $d\ge3$, we obtain, for **all** $d\ge2$,

$$
I_u+\frac{3}{4d}+\frac{9}{16d^2}\le1.
$$

### Balance

Write $x=x_u$. For $d\ge2$ we have $Q_ud\ge3/4+9x/4-9/(4d)$. Therefore

$$
5+4Q_udx-9x-4I_u\ \ge\
\left(3x-1-\frac{3}{2d}\right)^2\ge0.
$$

For $d=1$, $I_u=0$ and $Q_u=x$, so the left side is $(1-x)(5-4x)\ge0$. Summing, all charges cancel and $9(n-2R(G))\le5n$, as required.

## Matching construction

Take an integer $h\ge2$, and put $r=2h^2$. For levels $0\le i<h$ use

$$
N_i=r^h2^i,\qquad P_i=r^i,\qquad B_i=N_i/P_i=r^{h-i}2^i.
$$

Add level $h$ with $P_h=N_h=N_{h-1}$ and $B_h=1$. At each level label the vertices $0,\ldots,N_i-1$. Join distinct vertices on the same level or consecutive levels exactly when their labels agree modulo $P_j$, where $j$ is the larger level index. Thus the top level is a clique and the final level is a matching of leaves.

The $P_i$ form a divisibility chain. A vertex at level $i$ has $B_i-1$ neighbors on its own level, and, for $i>0$, exactly $A_i=N_{i-1}/P_i$ neighbors one level up. These two groups together form a clique: their labels agree modulo $P_i$, hence also modulo $P_{i-1}$ when $i>0$. All neighbors one level down agree modulo $P_{i+1}$ and form another clique. This proves claw-freeness. Since $A_i=B_i/2$ for $0<i<h$ and $A_h=1$, every vertex can reach the top, giving connectivity.

Count $2R$ by charging each same-level edge once at each end and each cross-level edge twice at its deeper end.

* At the top, same-level charges per vertex are at most $1$; at the last level they vanish. On an intermediate level both endpoints have degrees at least $B_i-1+A_i$, so these charges sum to at most $(B_i-1)/(B_i-1+A_i)\le2/3$ per vertex.
* At level $i>0$, the vertex degree is at least $A_i$. Each neighbor above has degree at least $B_{i-1}-1\ge h^2 A_i$, since $B_{i-1}=r A_i$ for intermediate levels and $B_{h-1}\ge r$ for the last step. All cross-level charges total at most $2/h$ per vertex.

With $S=\sum_{i<h}N_i=2N_h-N_0$, the order $n=S+N_h$ satisfies $S\le 2n/3$ and $hN_0\le n$. Hence

$$
2R\le \frac23 S+N_0+\frac{2n}{h}
\le \left(\frac49+\frac3h\right)n.
$$

Thus $R/n\le2/9+3/(2h)$ for each member of this family. Letting $h$ grow proves sharpness.

## Formalization

[Lean 4 proof](../../lean/Conjectures/RandicClawFreeInfimum.lean) (namespace `RandicClawFree`) uses half the sum over ordered adjacent pairs, counting each undirected edge twice. Theorems `lower` and `Layers.construction` give the two bounds; `sharp` proves that $2/9$ is the greatest lower bound of the set of connected ratios.
