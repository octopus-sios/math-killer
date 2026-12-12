# Two representations in arbitrary groups

**Answer to [Kourovka Notebook, No. 21, Problem 19.26](https://arxiv.org/abs/1401.0300) (Y. O. Hamidoune, communicated by W. Dicks): yes.** In fact, above the threshold in the problem, all uniquely represented products lie in a single row or a single column of the multiplication table.

Let $A,B$ be finite subsets of a group $G$. Write $a=|A|$, $b=|B|$, $P=AB$, $T=A\cdot_2 B$ (products of multiplicity at least two), $S=P\setminus T$ and

$$
D=2(a+b)-|P|-|T|.
$$

We prove that if $a,b\ge 2$ and $D>4$, then $T$ contains a left coset of size at least $D/2$. This is the formulation of the [Hamidoune problem by Dicks and Serra](https://doi.org/10.1016/j.ejc.2013.05.015), also [Campelles 2019, Conjecture 7](https://gapcomb.upc.edu/en/seminar-en/copy_of_ProblemSessionCampelles2019.pdf). The abelian case follows from [Grynkiewicz, Theorem 1.2](https://www.diambri.org/Mathpdfs/pollard--vFIN.pdf). See also [Hamidoune and Serra](https://arxiv.org/abs/0804.2593).

## The two transforms

We use the Kemperman transforms and the truncated count inequality of [Dicks and Ivanov, §4.8](https://arxiv.org/abs/math/0702363). For $x\in G$, put $A'=Ax$, $B'=x^{-1}B$. The rectangles $A\times B$ and $A'\times B'$ have identical product counts. Use the pairs

$$
(A_+,B_+)=(A\cup A',B\cap B'),\qquad
(A_-,B_-)=(A\cap A',B\cup B').
$$

Use subscripts for quantities attached to these pairs. The sums of side lengths add to $2(a+b)$. The union of the two new rectangles lies in the union of the old two, and the intersections are equal. Hence $P_\pm\subseteq P$ and the new multiplicities of any product add to at most twice its old multiplicity. In particular

* $P_+\cap P_-\cap S$ consists of **unique** products in both transforms;
* $P_+\cap T_-\subseteq T$ and $P_-\cap T_+\subseteq T$.

The latter two inclusions, by counting unions and intersections, give

$$
D_+ + D_- \ge 2D.
$$

We recall two standard Kemperman bounds, giving proofs to make the argument self-contained. For $u\in A$, $v\in B$, the column $Av$ and row $uB$ have sizes $a,b$. An intersection point $wv=uz$ gives $x=u^{-1}w=zv^{-1}$, so $ux\in A$ and $xv\in B$. Then $ux\in A\cap A'$ and $v\in B\cap B'$, so both transforms are nonempty on each side.

**Unique-product bound.** If $S\ne\varnothing$ then $|P|\ge a+b-1$. Otherwise take a counterexample minimizing $2|P|-(a+b)$ (nonnegative), then minimizing $b$. Choose $uv\in S$. The column and row above intersect away from $uv$, giving $x\ne 1$. The product $uv$ persists in both transforms, via $(u,v)$ in the plus rectangle and $(ux,x^{-1}v)$ in the minus rectangle. It is therefore unique in both. Also $x^{-1}v\notin B$ by uniqueness, so $b_+<b$. If $a_++b_+\ge a+b$, the plus pair contradicts minimality. Otherwise $a_-+b_->a+b$ and the minus pair does.

**Coset bound.** For nonempty factors, $P$ contains a left coset of size at least $a+b-|P|$. Indeed, among nonempty pairs with product contained in the given $P$, maximize the sum of sizes, then minimize the second size. Both sizes are bounded by $|P|$. Denote the selected pair by $X,Y$. For $u\in X$, $v\in Y$ and any $wv=uz\in Xv\cap uY$ as above, apply the transforms to $X,Y$. Since both are nonempty and their products lie in $P$, both sums of sizes are maximal. Minimality of $|Y|$ now gives $Y_+=Y$ and hence $X_+=X$, so $Xx=X$. Thus $Xz=Xv$. With $H$ the right stabilizer of $Xv$, this gives $v^{-1}z\in H$, proving

$$
Xv\cap uY\subseteq uvH\subseteq Xv\subseteq P.
$$

Since $Xv\cup uY\subseteq P$, that coset has size at least $|X|+|Y|-|P|\ge a+b-|P|$.

## Concentration of unique products

**Claim.** If $D>4$ and $S\ne\varnothing$, some one row or column contains every product in $S$.

Suppose not. Take a counterexample minimizing $4|P|-D$ and then minimizing $b$. The first quantity is nonnegative since $a,b\le |P|$.

**Step 1: the unique entries form a matching.** A cut means deleting one row or one column. Every cut leaves at least one original unique entry. Suppose a cut deletes at least two of them. The resulting pair has strictly smaller product set, its $T$ can only shrink, and its $D$ does not decrease. So its unique entries are covered by one row or column. This covers in particular all surviving original unique entries.

We now have two cuts of the original table whose deleted lines together cover $S$. Write $P_1,P_2$ for the product sets after making each cut **separately**. Each still has a unique product, so $|P_i|\ge a+b-2$ by the unique-product bound. But $P_1\cup P_2\subseteq P$ and $P_1\cap P_2\subseteq T$, since no original unique entry survives both. Thus $|P|+|T|\ge 2(a+b-2)$, impossible.

**Step 2: force common unique entries.** Choose $uv\in S$. By Step 1, the column $Av$ and row $uB$ with $uv$ removed both lie in $T$. Since $|T|<a+b-2$, they meet. Take the corresponding $x\ne 1$ above. As in the unique-product bound, $uv$ remains unique in both transforms and $b_+<b$. Put

$$
U=(P_+\cap P_-)\setminus T.
$$

This is a subset of $S$, unique in both transforms. The crucial point is that the two unique-product bounds apply **simultaneously**. They give

$$
2(a+b)-2\le |P_+|+|P_-|
\le |P|+|T|+|U|,
\qquad |U|\ge D-2\ge 3.
$$

**Step 3: descend.** In either transformed table any row contains at most two products from $U$: its entries come from the corresponding rows of the two old rectangles, each of which has at most one element of $S$ by Step 1 and translation. The same holds for columns. Thus neither transformed table admits a single line covering its unique entries.

If $D_+\ge D$, the plus pair contradicts minimality by $P_+\subseteq P$ and $b_+<b$. Otherwise $D_->D$ and the minus pair contradicts minimality. This proves the claim.

## Conclusion

Assume $a,b\ge 2$ and $D>4$. If $S$ is empty, the coset bound in $P=T$ suffices. Otherwise $|S|=D+2|P|-2(a+b)\ge D-2\ge3$ by the unique-product bound. Make the cut given by the claim. Both factors remain nonempty and the remaining product set is precisely $T$: each repeated product has representations in distinct rows and distinct columns. The coset bound in that set gives size at least

$$
a+b-1-|T|=\frac{D+|S|-2}{2}\ge D/2.
$$

No commutativity, finiteness of the ambient group or normality of a subgroup is required.

The bound in the unique-product case is even $D-2$, since $|S|\ge D-2$. This is sharp: take a finite subgroup $H$ of order $h\ge3$, $x\notin H$, $A=H\cup\{x\}$, $B=H$. Then $S=xH$, $T=H$ and $D=h+2$.
