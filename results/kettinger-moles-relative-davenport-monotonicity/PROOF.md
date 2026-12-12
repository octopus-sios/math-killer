> **Extension (2026-12-12, higher-exponent family in Lean 4):** Conjecture 2.16 and the index $\ge 3$ repair of Conjecture 2.17 are now also formalized end-to-end in Lean 4 for the higher-exponent family $G = A \oplus C_m \oplus C_q$ ($p \ne q$ primes, $A$ a finite $p$-group, $m = p^{a+1}$, $c = d^*(A) < m$, and either $q < p$ or $c < p\exp A$), together with `pure_value`: see [**PROOF_HIGHER_EXPONENT.md**](PROOF_HIGHER_EXPONENT.md) and [`DavenportBeyondPQ.lean`](../../lean/Conjectures/DavenportBeyondPQ.lean).

# Relative Davenport monotonicity at exponent $pq$

**Source.** Jared Kettinger and Grant Moles, [*Elasticity of Orders from the S-relative Davenport Constant*](https://arxiv.org/abs/2605.17595v2), Definition 2.4 and Conjectures 2.16–2.17. See [the source excerpts](SOURCE.tex).

**Theorem.** Let $p,q$ be distinct primes and $G$ a finite abelian group killed by $pq$. There is no restriction on the ranks of its two primary components.

1. For every $H\le G$ and $\alpha,\beta\in G/H$ with $\beta\in\langle\alpha\rangle$,
   $d_\alpha(G)\ge d_\beta(G)$.
2. For $H_1<H_2\le G$ with $[H_2:H_1]\ge 3$ and every $g\in G$,
   $d_{g+H_2}(G)=d_{(g+H_2)\setminus(g+H_1)}(G)$.

This proves Conjecture 2.16 in the stated exponent range, and gives a corrected form of Conjecture 2.17 there. The second assertion needs an exception: already for $G=H_2=C_2$, $H_1=0$ and $g=1$, deleting the smaller coset leaves only zero, dropping the value from one to zero. This also precludes the unrestricted cyclic assertion of Corollary 2.15.

For a nonempty subset $S$ of $G$, $d_S(G)$ is the maximum length of a sequence with sum in $S$ and no nonempty zero-sum subsequence, with default value zero. Repetitions are allowed. A coset denotes its set of representatives. The maximum exists since a zero-sum-free sequence has distinct partial sums, including the initial zero.

## Moving a total into both factors

Call an element of $P\times Q$ **mixed** if both coordinates are nonzero. We first allow $P,Q$ to be any two nontrivial abelian groups.

**Lemma.** Given a nonempty zero-sum-free sequence over $P\times Q$, one can obtain a zero-sum-free sequence at least as long with mixed total.

Let $y$ be the original total. If there is a mixed term $a$, replace that occurrence by $-y$. The new total is $-a$. A zero-sum subsequence using the replacement would mean that some of the other terms sum to $y$, leaving a nonempty zero-sum complement in the original sequence. This is the usual exchange via a minimal zero-sum sequence (compare [Skałba, Lemma 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa64/aa6416.pdf)).

Otherwise all terms lie on the two axes. The sum of the terms on each occupied axis is nonzero, so if both axes occur we are done. If only one occurs, append a nonzero term on the other. The new coordinate rules out any zero-sum subsequence using this last term. This proves the lemma.

## From support to prescribed totals

For our $G$, write $P=G[p]$ and $Q=G[q]$, where $G[m]$ denotes the subgroup killed by $m$. Bézout gives $G=P\oplus Q$: if $up+vq=1$, the projections are multiplication by $vq$ and by $up$, respectively. In particular **each projection preserves every subgroup** of $G$.

Write $\operatorname{supp}(y)$ for the set of nonzero coordinates of $y$ in this two-factor decomposition. For any nonempty zero-sum-free sequence of total $y$, we can construct one at least as long of any prescribed total $x$ satisfying

$$
\operatorname{supp}(y)\subseteq\operatorname{supp}(x).
$$

Indeed $y\ne 0$. For strict inclusion, $x$ must be mixed, so use the lemma first. We now have a total of exactly the desired support. Each factor is a vector space over its prime field, so its linear automorphisms act transitively on its nonzero vectors. Apply an automorphism on each factor to get total $x$, preserving zero-sum-freeness. In particular, if both factors are nontrivial, **every mixed total realizes the unrestricted maximum** $d_G(G)$, without having to compute that maximum.

## Comparing cosets

Take a representative $a$ of $\alpha$ and a total $y\in\beta$ of a nonempty zero-sum-free sequence. Then $y-ka\in H$ for some integer $k$. Form $x$ from $a$ by replacing every zero coordinate by the corresponding coordinate of $y$. Each change adds a projection of $y-ka$, hence an element of $H$. Thus $x\in\alpha$ and its support contains that of $y$. The transfer above proves part 1.

## Deleting a smaller coset

Suppose a nonempty zero-sum-free sequence has total $y\in g+H_2$. We need only handle $y\in g+H_1$. It suffices to find a shift $z\in H_2\setminus H_1$ such that $y+z$ keeps every nonzero coordinate of $y$.

Relabel so that $q$ is odd. If some $(0,b)\in H_2\setminus H_1$, both signs of this element are available. They are distinct, so at most one cancels the second coordinate. Otherwise the $Q$-projection of every element of $H_2$ belongs to $H_1$. Choose $u,v\in H_2$ representing two distinct nonzero classes modulo $H_1$. Their $P$-projections still represent these two classes, so both projections belong to $H_2\setminus H_1$ and at most one cancels the first coordinate.

In either case transfer to $y+z$. The reverse inequality follows by inclusion. This proves part 2.

## Scope and verification

The proof of part 1 does not settle the conjecture for arbitrary finite abelian groups. With higher prime powers, nonzero vectors in one primary component need not be automorphic; with three primary components, mixing across a given split need not hit all three at once. For the distinct case of a single prime-power group, [Skałba, Theorem 3](https://matwbn.icm.edu.pl/ksiazki/aa/aa64/aa6416.pdf) already gives a formula for each nonzero singleton.

The [Lean 4 proof](../../lean/Conjectures/KettingerMolesRelativeDavenportMonotonicity.lean) uses multisets to retain multiplicities. `mixed_total` and `transfer` are the two witness lemmas. `monotonicity` and `deletion` prove parts 1 and 2. `ThreeClasses` expresses the index condition by the two nonzero distinct classes used above.
