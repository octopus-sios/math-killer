# Closing the broom: even cycles with pendant edges

**Theorem.** For $m\ge4$, $k\ge m$ and $k+m$ odd,

$$
R(C_{2m}^k)=2k+2m-1 .
$$

Here the $k$ new leaves are all at **one** cycle vertex, and copies need not be induced. This answers Question 6.1 of [Om Shah, arXiv:2612.03131](https://arxiv.org/abs/2612.03131) affirmatively. In particular it gives the lower of the two values discussed there, not the star Ramsey number predicted by Low and Kapbasov's [Conjecture 4.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf) in this parity. Since $k\ge m+1$, this is exactly the value for the broom obtained by deleting a cycle edge incident with the centre, by [Yu and Li, Theorem 2](https://doi.org/10.37236/5419).

Write $h=k+m-1$, so $h$ is even and $h\ge2m$. On $2h$ vertices use two red cliques of size $h$ with all edges between them blue, as in the known lower bound. A red copy cannot fit in one clique; a blue cycle uses $m$ vertices in each part, leaving each vertex of the cycle only $h-m=k-1$ blue neighbours outside it.

We prove the upper bound on $2h+1$ vertices. The two cases use quite different mechanisms. In a balanced colouring we can extend a longest path in a neighbourhood and correct its length by shifting one end. Otherwise we use Shah's idea of looking for a cycle across a cut and then counting edges out of it. The key to the latter argument is that even the vertices losing one unit of degree in this count can be used, provided two vertices have higher degree.

## Balanced colourings

Suppose every vertex has $h$ neighbours of each colour. Fix $v$ and write $A,B$ for its red and blue neighbourhoods, respectively. Each $z\in B$ has as many red neighbours in $B$ as blue neighbours in $A$, and similarly with colours and parts exchanged. Thus

$$
2e_R(B)+2e_B(A)=h^2 .
$$

By symmetry assume $e_R(B)\ge h^2/4$. Let $P=p_1\ldots p_q$ be a longest red path in $B$. Then $q\ge h/2+1\ge m+1$ by the Erdős–Gallai path bound $2e_R(B)\le(q-1)h$.

For completeness, in any graph with no path on more than $q$ vertices the sum of degrees is at most $(q-1)$ times the order. Induct on the order, deleting a vertex of degree at most $(q-1)/2$ if possible. Otherwise take a longest path in any component. If its order is at most two it spans the component. For order $j\ge3$, both ends have all neighbours on the path and their degrees sum to more than $j-1$. Some consecutive pair has its first vertex adjacent to the last endpoint and its second adjacent to the first endpoint. Hence the path vertices lie on a cycle, so exhaust the component by maximality. Delete that component, whose order is at most $q$, and apply induction.

We want a red path on $2m-1$ vertices with ends in $A$ and at least $m$ vertices in $B$: closing through $v$ then leaves at least $h-(m-1)=k$ available red leaves.

If $q\ge2m-3$, take a subpath in $B$ on $2m-3$ vertices. Every vertex of $B$ has a red neighbour in $A$, and has at least two unless it is red to all the rest of $B$ (call it full). So we may attach distinct red neighbours in $A$ to the ends unless both ends are full. In that case the path closes to a cycle; if a non-full vertex occurs on it, open it there. If all its vertices are full but there is a non-full vertex elsewhere in $B$, use that vertex followed by $2m-4$ full vertices. Finally, if $B$ is a red clique, not all its vertices can have the same red neighbour in $A$, since that neighbour is red also to $v$. Choose the ends accordingly.

Now $q\le2m-4$. Put $t=2m-1-q$, so $3\le t\le h-q-1$. Reserve a red neighbour $a_0\in A$ of $p_2$. Extend $P$ at $p_q$ greedily by $t-1$ vertices avoiding $v,a_0$: even just before the last step there are at most $q+t-3$ other path vertices and two reservations to avoid, fewer than $h$.

If the extension ends in $A$, attach a new vertex of $A$ at $p_1$, possible since $p_1$ has at least $h-q+1$ red neighbours there by maximality of $P$. Otherwise let its end be $z\in B$. No two consecutive vertices of $P$ are red neighbours of $z$, by insertion. Hence $z$ has at least $q-\lceil q/2\rceil+1$ red neighbours in $A$ (there are only $h-q-1$ possible red neighbours in $B$ off $P$). In fact neither endpoint is a red neighbour, giving at least $\lceil q/2\rceil+1$ red neighbours in $A$.

* If one is unused and different from $a_0$, append it, drop $p_1$ and prepend $a_0$ before $p_2$. We still have at least $q-1\ge m$ vertices in $B$.
* Otherwise the extension contains at least $\lceil q/2\rceil$ red neighbours of $z$ in $A$. At least one of them is followed by a vertex in $A$: otherwise the $t-1<q$ extension vertices would include at least $2\lceil q/2\rceil$ vertices. Follow the path up through this neighbour, jump to $z$ and follow the remaining segment backwards. This ends in $A$, reducing to the earlier attachment at $p_1$.

## A bipartite covering lemma

For a bipartite graph on $X,Y$, write $N(x)\subseteq Y$ for the neighbourhood of $x\in X$. Suppose $2\le |X|\le d$, and $|N(x)|\ge d$ throughout $X$. There is a cycle covering $X$ in any of these cases:

1. $|Y|\le2d-2$;
2. $|Y|=2d-1$, $d>|X|$, and either some vertex of $X$ has degree greater than $d$ or there are at least three distinct neighbourhoods in $X$;
3. $|Y|=2d$, two distinct vertices $v,w\in X$ have degree at least $d+1$, and $|N(v)\cap N(x)|\ge2$ for every $x\ne v$ in $X$.

Case 1 is Jackson's theorem; case 2 follows also from Theorem 1.7 of [Kostochka, Luo and Zirlin](https://arxiv.org/abs/1905.03758). We give a common proof, adapting their tight-pair argument. In case 3 we do not require 2-connectivity or exclude degree-one vertices in $Y$.

Induct on $|X|$, retaining the distinguished vertices. For two vertices two common neighbours suffice and exist in each applicable case. When retaining three vertices with distinct neighbourhoods in case 2, start instead at order three: we have a cycle covering two vertices since three sets of size at least $d$ with pairwise intersections of size at most one have union of size at least $3d-3>2d-1$. Thus we can already use the argument below at order three. Otherwise, by induction take a cycle covering all but one vertex $x$ of $X$. Among all such pairs (allowing the omitted vertex to vary), maximize the number $t$ of neighbours of $x$ on the cycle. Write the cycle as

$$
y_1x_1y_2x_2\cdots y_\ell x_\ell y_1,\qquad
T=N(x)\cap F,\quad F=\{y_1,\ldots,y_\ell\},\quad \ell=|X|-1\le d-1 .
$$

Subscripts are cyclic. We suppose no covering cycle exists.

**At least two contacts.** Suppose $t\ge2$. The vertices of $S=\{x\}\cup\{x_i:y_i\in T\}$ have pairwise disjoint neighbourhoods outside $F$. Indeed, a shared neighbour $p$ of $x,x_i$ there lets us replace $y_ix_i$ by $y_ixpx_i$. For a shared neighbour $p$ of two successors $x_i,x_j$, remove $y_ix_i,y_jx_j$ and join the two paths by $y_ixy_j$ and $x_ipx_j$.

Let $M$ count the missing incidences from those $t$ successors to $F$, and $E$ the sum of the degree excesses over $d$ on $S$. Counting $F$ and the disjoint outside neighbourhoods gives

$$
|Y|\ge \ell+(d-t)+t(d-\ell)+M+E,
\qquad (t-1)(d-\ell-1)+M+E+(2d-|Y|)\le1 .
$$

In cases 1 and 2 this is already impossible (in case 2, $d>\ell+1$). In case 3 if $t=\ell$, then $S=X$ and $E\ge2$, also impossible. Otherwise $M\le1$, so some successor, say $x_1$ after rotation, is adjacent to all of $F$. For each other $y_j\in T$ we can omit $x_j$ instead of $x$ on the same $F$: follow $y_1,x,y_j$, go backwards along the old cycle to $x_1$, jump to $y_{j+1}$ and continue forwards to $y_1$ (the jump may itself close the cycle). By maximality $x_j$ sees at most $t$ of $F$. Thus $1\ge M\ge(t-1)(\ell-t)$, forcing $t=2,\ell=3,M=1$. The inequality forces case 3 and $E=0$, impossible since the three vertices of $S$ among four must include a distinguished vertex.

**One contact.** Suppose $T=\{y_1\}$. There is an $x_j$ sharing a neighbour with $x$ outside $F$: otherwise every $N(x_i)$ would avoid $N(x)\setminus\{y_1\}$, impossible in cases 1 and 3 by the common-neighbour guarantees, and in case 2 forcing all $N(x_i)$ to equal the same $d$-set and $|N(x)|=d$, contrary to either alternative. Necessarily $1<j<\ell$, since at either end we could insert $x$ and the shared neighbour next to $y_1$. Also $x_1$ must miss $y_{j+1}$: otherwise follow $y_1,x$, the shared neighbour, $x_j$, then backwards to $x_1$, jump to $y_{j+1}$ and finish forwards.

Now $N(x_1)$ avoids $N(x)\setminus\{y_1\}$ and also $y_{j+1}$. These exclusions force $|Y|=2d$, $|N(x)|=|N(x_1)|=d$, and $x_1$ misses no other vertex of $F$. Thus $x_j$ is the only cycle vertex in $X$ sharing a neighbour outside $F$ with $x$. Of the two distinguished vertices at least one, say $x_i\ne x_j$, therefore avoids $N(x)\setminus\{y_1\}$. Its degree is at least $d+1$, so it sees all of $F$. Reorder the cycle starting $y_1,x_i$, backwards to $x_1$, then via $y_{i+1}$ and forwards to $y_1$; this works since $i\ne j$ and includes the case $i=\ell$. The successor of $y_1$ now sees all of $F$, contradicting the necessary miss just proved.

**No contacts.** No two cyclically consecutive $X$-vertices can both share neighbours with $x$: distinct shares give an insertion in place of their intervening connector, and a common share can itself replace that connector to increase $t$. This immediately rules out cases 1 and 2 by pairwise intersection. In case 3 there are distinct cycle vertices $u,w'$ in $X$ sharing neighbours $p,q$ respectively with $x$, with $p\ne q$: one has at least two common neighbours with $x$ and a second has at least one, by the hypotheses. Thus the next $X$-vertices after $u,w'$ both avoid $N(x)$, so both see all of $Y\setminus N(x)$, which has size $d$ and contains $F$. Delete the two intervening connectors (each between one chosen vertex and its successor). Join $u,w'$ by $upxqw'$ and their successors by a spare connector in $Y\setminus(N(x)\cup F)$. This joins the two paths to a covering cycle. The lemma follows.

## Unbalanced colourings

By symmetry take $v$ red to a set $A$ of size $h+1$. Put $B=V\setminus(A\cup\{v\})$, so $|B|=h-1$. We allow additional red neighbours of $v$ in $B$. Suppose there is no monochromatic copy.

Write $|A|=2d-1$, so $d\ge m+1$. If $m-1$ vertices in $B$ each have at least $d$ red neighbours in $A$, apply case 2 to these vertices together with $v$, using $A$ for connectors. The resulting red cycle through $v$ leaves $k$ vertices of $A$ unused. Hence at least $h-1-(m-2)\ge m$ vertices in $B$ have at least $d$ blue neighbours in $A$.

We claim there is a blue cycle $C$ of length $2m$ alternating between $A$ and $B$. Otherwise among the vertices just counted, all blue neighbourhoods in $A$ have size exactly $d$ and there are at most two different ones: if not, choose $m$ vertices witnessing a violation and apply case 2. A single neighbourhood gives a complete bipartite graph and hence the cycle. If the two neighbourhoods share at least two vertices we also get a cycle: order the chosen $m$ vertices in two consecutive groups, use different common neighbours for the two transitions, then choose the remaining connectors greedily within each group since $d>m$.

Thus the two $d$-sets meet in just one vertex. Their complements $L,R$ in $A$ are disjoint of size $d-1\ge m$. Each of the counted vertices is red to all of one part $L$ or $R$, and both types occur. Any remaining vertex of $B$ has at least $d$ red neighbours in $A$. If such a vertex has red neighbours in both $L$ and $R$, take it between two nonempty groups of the counted vertices of the respective types, using $m-2$ counted vertices in total (possible as $m\ge4$). This gives a red path alternating between $A$ and $B$, beginning and ending in $A$ with $m-1$ vertices of $B$: use those two red neighbours at the junction, filling the other $A$ positions from the corresponding part. Otherwise every vertex in $B$ is red to all of $L$ or all of $R$, so at least $m-1$ are red to one fixed part and give the same kind of path. Closing through $v$ gives the forbidden red copy, proving the claim.

Set $D=V\setminus(V(C)\cup\{v\})$ and $s=k-1\ge m$. Thus $|D|=2s$. Call the vertices of $C$ red to $v$ the set $W$, and the others $U$. Write $|W|=m+r$, $|U|=m-r$; here $0\le r\le m$ because $C$ uses $m$ vertices of $A$. For $z$ on $C$ or equal to $v$ let $S_z$ be its red neighbourhood in $D$. Then

$$
|S_v|\ge s+1,\qquad |S_u|\ge s+1\ (u\in U),\qquad |S_w|\ge s\ (w\in W).
$$

Indeed $v$ sees the $k$ unused vertices of $A$ in red. Each cycle vertex must see at least $k$ of the $2k-1$ vertices off $C$ in red, else it centres a blue copy.

Suppose first $r<m$. We will take $m-1$ vertices of $C$, including at most $r$ from $W$, and make a red cycle with them and $v$ using $m$ connectors in $D$. It then uses at most $m+r$ red neighbours of $v$, leaving at least $k$ since $v$ is red to $W$ and $S_v$.

For $r\le1$ take $m-1$ from $U$ and apply case 1 with degree parameter $s+1$. For $2\le r<m$ take all of $U$ and seek $r-1$ vertices $w\in W$ with $|S_w\cap S_v|\ge2$. If available, case 3 with parameter $s$ applies, since $U$ is nonempty and each $S_u$ meets $S_v$ in at least two elements. If not, at least $m+2$ vertices of $W$ see at most one point of $S_v$ in red. Each must then see all of $D\setminus S_v$ in red and this set has size $s-1\ge m-1$. Alternate $m$ of these vertices with $m-1$ connectors there, and close through $v$, saving all of $S_v$ for leaves.

Finally let $r=m$. It suffices to find a red alternating path with $m$ vertices of $W$, using $m-1$ connectors in $D$: close through $v$ and use the $m$ unused vertices of $W$ and at least $k-(m-1)$ unused vertices of $S_v$. Take a longest such alternating path with both ends in $W$ (without prescribing its length), using $j$ vertices of $W$. If $j<m$, at least $s-j+1\ge2$ unused connectors adjacent to one endpoint in red are unavailable as red neighbours of **any** unused vertex of $W$, by maximality. Thus $m$ unused vertices of $W$ have red degree at least $s$ on at most $2s-2$ connectors. Case 1 gives a red alternating cycle covering them, from which we get the desired path by deleting one connector. This completes the proof.
