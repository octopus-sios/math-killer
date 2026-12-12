# Smaller intersections for finite languages

For a composite finite language of index $N$ over an alphabet $\Sigma$,
we prove both

$$
 \mathrm{width}(L)=O(N|\Sigma|),\qquad
 \mathrm{width}(L)=O(N\log^3 N).
$$

Thus the upper bound **is linear for every fixed alphabet**, including the binary case with a matching lower bound. Whether it is linear with an absolute constant independent of the alphabet remains open.

The question is from D. A. Spenner, [DFAs with Exponential Width](https://arxiv.org/abs/2612.05989v1), §5 p.17. Compare Theorems 4.1 and 4.2 (upper bound $O(N^2\log N)$ and binary linear lower bound). We use his reduction in Appendix D.1, giving details below. The new part replaces the four final constructions for linear non-safety automata with a waiting test and, to improve the alphabet-independent bound, a second test on the same chain of states with dyadic threshold blocks and halving pass budgets.

Width means the least positive number of DFAs with strictly fewer than $N$ states whose languages intersect to give $L$. Here $N$ is the number of states of the minimal complete DFA for $L$. Factors need not be acyclic; they may always be minimized.

## Reduction to a chain

Let $A$ be the minimal DFA. It has a unique dead state, and all other states are live (some continuation is accepted). Indeed every state is reachable by minimality, and long enough words reach a dead state since $L$ is finite. A cycle through a live state would imply infinitely many accepted words. The empty language, of index one, is not composite. Let $n$ be the maximum accepted length; a longest word visits $n+1$ distinct live states, so $N\ge n+2$.

In all cases include the factor obtained by deleting the dead state and redirecting incoming transitions to the initial state. This accepts $L$ and handles every rejection ending in a live state.

If $N>n+2$, include a length at most $n$ test ($n+2$ states). Two live states are incomparable by reachability, since otherwise a path through all live states could be extended to acceptance. For each of these two and any distinct noninitial live state, delete that pair and divert transitions into them to one new accepting sink. Neither deleted state is initial. Such factors accept $L$. A word of length at most $n$ reaching the dead state misses at least two live states, including one of the incomparable pair, so one such factor rejects it. This costs $O(N)$ factors.

Henceforth $N=n+2$. Number the live states $0,\ldots,n$ along a longest word, and the dead state $n+1$. Every transition from a live state strictly increases the index. State $n$ is accepting. Write $\delta$ for the transition function and call a letter good at step $i$ if it sends $i-1$ to $i$, for $1\le i\le n$. Every letter has a last **bad** step $f(a)$: otherwise $a^n$ is accepted. In that case every smaller factor containing $L$ revisits a state while reading $a^{n+1}$, so the state after $a^n$ is on a cycle. Taking a common positive multiple of the periods shows that any proposed finite decomposition also accepts a longer unary word. This argument includes $n=0$, so $n\ge1$ here.

For each $1\le i\le n$ include the following factor (Spenner's dotted construction). Delete state $i$, reject only at the dead state, and:

- below $i-1$ simulate $A$ but redirect arrivals at $i$ to $i-1$;
- at $i-1$ wait on good letters for step $i$, moving to $i+1$ on others;
- above $i$ advance one per letter, stopping at the dead state.

It never gets ahead of $A$: the two agree until redirection or the waiting state, and the two-step jump either uses a bad letter at the matching state or spends a lead already held by $A$. Every run reaching the dead state while skipping a live state is handled: take $i$ the last skipped state. On the transition crossing $i$ both machines reach $i+1$, and enough letters remain to reach the dead state by single steps. Also, before position $t\ge i$ the factor is at least at $i-1$. If the letter there is bad at $i$ and at least $n-i$ letters follow, the factor rejects.

Consequently any rejection still to handle is a word $w=a_1\cdots a_m$ of length $m=n+e$, $e\ge1$, satisfying

$$
 a_t\text{ is good at every }i\in[1,n]\cap[t-e,t]. \tag{1}
$$

In particular the first $n$ letters follow the chain exactly.

### When every live state accepts

We recall the argument behind Spenner's compression-extension criterion. There must be a step $j$ such that for each good letter $a$ at $j$, some $b<j-1$ satisfies $\delta(b,a)\ge j$. If not, choose a good letter $c_j$ at each step with $\delta(b,c_j)<j$ for all such $b$. The word $c_1\cdots c_n c_n$ is rejected, but every deletion of a nonempty interval gives an accepted word. Indeed a deletion reaching the end leaves an accepted prefix; otherwise after the deletion the run stays strictly below the original index through step $n$ by the choice of letters. The duplicate last letter cannot kill it: from $n-1$ it goes to $n$, and from lower indices it stays below $n$. Thus any rejecting factor containing $L$ would visit $n+2$ distinct states on this word, impossible.

Fix such a $j$ and include one factor per $0\le b<j-1$. Delete $j-1$ and reject only at the dead state. Below $b$ simulate $A$ but redirect arrivals at $j-1$ to $b$. At $b$ jump to $j$ on letters with $\delta(b,a)\ge j$; otherwise follow the cycle $b,b+1,\ldots,j-2,b$ one step, with all intermediate moves unconditional (a self-loop if $b=j-2$). From $j$ onwards advance one per letter, stopping at the dead state. It never gets ahead: when at $b$, the original state is either $b$ or at least $j-1$, since completing the cycle even from an intermediate state brings the original index to at least $j-1$. So the jump is safe. For (1), choose $b$ witnessing the condition for $a_j$. The factor follows the chain to $b$, completes one cycle by position $j-1$, then jumps at $j$ and rejects by position $n+1$. This costs $O(N)$ factors.

## The new waiting tests

Now fix a rejecting live state $d<n$ and put $h=n-d$. Each further factor has states $0,\ldots,n$, initially $0$, rejecting only at $d$. Below $d$ simulate $A$ (redirect dead transitions arbitrarily); from $d$ advance to $d+1$. Above $d$ advance by one except for specified waits (self-loops), with an advance at $n$ **resetting** to $d-r$ for a fixed $0\le r\le d$. Every such factor accepts $L$: until a dead transition or reset, it agrees below $d$ and then never gets ahead of $A$. At a reset the original run is necessarily dead. Thus the parameters of the tests can be enumerated freely within these ranges.

Count positions backwards by $y=m-t$, the number of letters remaining after the current one. Write

$$
 f_y=f(a_{m-y}),\qquad p_y=\max(0,d-f_y).
$$

A reset with $r$ letters remaining gives rejection if $p_y>y$ for $0\le y<r$. Indeed then $f_y<d-y$ and each remaining letter advances by one to finish exactly at $d$.

Include all $d+1$ no-wait factors. They suffice if $p_y>y$ for every $0\le y<e-1$, since then $e-1\le d$ and the reset can use $r=e-1$. Otherwise let

$$
 x=\min\{y:0\le y<e-1,\ p_y\le y\}.
$$

Thus $x\le d$, and **any** correctly timed reset with $0\le r\le x$ works.

Call a position late if $f_y<n-y$; by (1) every other position has $f_y>m-y$. In particular $x$ is late because $m-x>n$. For $p_x\le b\le d$ define

$$
 T(b)=\max\{y:\ m-y\ge d+2,\ y\text{ is late and } p_y\le b\}.
$$

This is the first such position in reading order after position $d+1$. The set contains $x$ since $m-x\ge n+2$. We have

$$
 x\le T(b)\le h+b-1, \tag{2}
$$

since $d-b\le f_y<n-y$ on this set.

### A single gate: linear for fixed alphabets

For a threshold $b$ and a guess $T=T(b)$ use

$$
 k=\max(d+1,n-T),\qquad r=T-(n-k)=\max(0,T-h+1).
$$

At state $k$ wait until $d-b\le f(a)\le k$; elsewhere advance. On (1) the factor is at $k$ after $k$ letters. No earlier letter tested before the target can release it: such a letter at position $t>k$ with $f(a_t)\le k$ must be late, and the lower bound means $p_{m-t}\le b$. At the target $t=m-T$ we need $t>k$. For $k=n-T$ this is automatic; for $k=d+1$ it holds whenever $T\le h+e-2$. This is guaranteed by the restriction in the definition of $T(b)$. In that case the letter releases the gate since $f_T<n-T\le k$, and the reset occurs exactly with $r$ letters left.

Take $b=p_x$. Then (2) gives $r\le b\le x\le e-2$, so the test works. There are at most $|\Sigma|$ possible values of $p_x$ and for each only $h$ guesses $b\le T\le h+b-1$. This proves the fixed-alphabet assertion. In particular for $d=0$ it already gives an absolute linear bound.

### Explicit bound and formalization

In particular

$$
 \mathrm{width}(L) \le (|\Sigma|+3)N .
$$

Indeed the nonlinear list uses at most $2+2N$ factors; on a chain we have $1+n$ preliminary factors and then either at most $n$ cycle tests, or at most $d+1+h|\Sigma|$ waiting tests.

The theorem [AdfaLinearWidth.finite_width](../../lean/Conjectures/AdfaLinearWidth.lean) proves this explicit inequality in Lean, from the complete DFA and intersection definitions. It even allows any state count $N$ for the given DFA when a decomposition into DFAs of size below $N$ is given. It uses zero-based positions for letters, allows all $0\le T<n$ for each letter, and on choosing the letter at $x$ uses $f_x$ itself as the lower cutoff (possibly stronger than $d-p_x$). This still includes position $x$ and preserves (2). The no-wait cases use a gate at $n$ which passes every letter. The next, alphabet-independent improvement is a separate paper proof.

## A near-linear bound independent of alphabet size

We now replace the single-gate *list* (not the no-wait factors) with a much shorter list when the alphabet is large. The difficulty with rounding the threshold $x$ up is that the gate can release too early. Our second test will cause enough additional delay to compensate, but not enough to exhaust the suffix of length $x$. To see why the list is small, note two features:

- The scale of rounding depends both on the length of the suffix and on the **slack** in (2). Except for a bounded number of blocks per scale, only guesses close to the upper bound in (2) are needed.
- To obtain the additional delay, we test for consecutive advances in a series of windows, with just two possible numbers of advances per window. Failure to find a suitable delay forces the number of passes in the next window to fall below a budget which halves at each step.

If $T(0)$ exists (a late position with $p_y=0$ after position $d+1$), the single-gate list for $b=0$, $0\le T<h$, works with reset parameter zero. Hence assume there is no such position. In particular $p_x>0$ and $d\ge x\ge 1$. Put

$$
 U=T(x),\qquad L_0=h-1+x-U.
$$

By (2), $0\le L_0\le h-1$. The single gates with threshold $x$ work with the exact guess $T=U$. Include them for:

- $1\le x\le\min(7,d)$, all $x\le T\le h-1+x$;
- each $1\le x\le d$, the at most twelve guesses in that range with $h-1+x-T<12$.

Henceforth $x\ge 8$, $L_0\ge 12$.

### Scales and threshold blocks

For a power of two $D=2^j$ with $j\ge 0$, let $W(D)=4D(j+3)$. For the proof choose the **largest** such $D$ with

$$
 8D\le x,\qquad W(D)\le L_0.
$$

The list includes tests for every scale with $8D\le d$, $W(D)\le h-1$. At this scale partition $1,\ldots,d$ into consecutive blocks of length $D$ (the last may be shorter). For each block $[A,B]$ put

$$
 M=\begin{cases}
 h & \text{if }A<16D,\\
 W(2D) & \text{otherwise}.
 \end{cases}
$$

In the block containing $x$ at the chosen scale we always have $L_0\le M$, by maximality. For each block include single-gate tests with threshold $B$ and guesses

$$
 \max(A,h-1+A-M)\le T\le h-1+B .
$$

Write $T_0=T(B)$ for the block containing $x$. Since $T_0\ge U$, the correct guess is listed. If $T_0\le h-1+x$ this already works since $r\le x$. Otherwise

$$
 T_0=h-1+Y,\qquad x<Y\le B,\qquad
 L_0<T_0-U=L_0+Y-x\le M+D.
$$

For the additional tests in this block use the first gate at $d+1$, waiting until $d-B\le f(a)\le d+1$. As proved above, it releases at $T_0$. Without further waits, the reset would occur with $Y$ letters left. After release, the $h-1$ remaining advances start at state $d+2$ and include the reset at $n$.

### Selecting a letter test

Consider the $W(D)$ positions immediately following this first release. They all precede $U$ in reading order. None can have $p_y=p_U$: indeed $p_U>0$, so such a position would have $f_y<d$ and hence be late by (1), contradicting the definition of $U$. Divide these positions in reading order into windows numbered $0,\ldots,j+2$, each of length $4D$.

Encode $0,\ldots,d$ by binary strings of length $16\ell$, where $\ell=\lceil\log_2(d+1)\rceil$, with pairwise distances at least $4\ell$. For existence, choose all bits independently and uniformly. For two codes the distance $Z$ satisfies

$$
 \Pr(Z\le 4\ell)\le 2^{4\ell}\mathbb E[2^{-Z}]
 =\big(16(3/4)^{16}\big)^\ell < 2^{-2\ell}.
$$

The union bound over pairs suffices. For each bit and bit value let $F$ test that bit of the code of the current letter's $p=\max(0,d-f(a))$. Some test passes at $U$ but fails at least $D$ times in window zero, by averaging over bits. Fix this $F$ for the proof, and include the following lists for every such bit test and block.

### A window without passes

For each integer

$$
 \max(0,h-1-M-D)\le s\le h-2
$$

add a second gate at $n-s$, waiting until $F$ passes. Otherwise advance normally after the first gate, resetting with $r=A$. The second gate first tests at backward position $Y+s$.

Suppose a whole window fails. Let $s_1$ be chosen so $Y+s_1$ is the largest backward index of that window, and put $s_0=\max(0,U-Y)$. Then $s_0\le s_1\le h-2$, and $U-Y=h-1-(T_0-U)\ge h-1-M-D$. For $s_0\le s\le s_1$, let $z_s$ be the largest $y\le Y+s$ passing $F$. This exists since $U$ qualifies. The predicted number of letters left at reset is $z_s-s$ (negative means the word would end first). At $s_0$ it is at least $\min(U,Y)\ge A$. At $s_1$ it is at most $Y-4D\le A$. Since $z_s$ is nondecreasing, the prediction decreases by at most one per increment of $s$. Thus it equals $A$ for some listed $s$, giving rejection.

### Halving the pass budget

Now suppose every window has a pass. Let $P_i$ count passes in window $i$, and put $K_i=4D/2^i$. For $0\le i\le j+1$ and $k\in\{K_i,K_i/2\}$ include the following tests. After release of the first gate, advance unconditionally for $4Di$ letters. At the next $k$ states require $F$ for advancement, waiting otherwise. From then on advance normally. These states fit since $4Di+k\le W(D)\le h-1$. Include the integer reset parameters

$$
 \max(0,A-8D)\le r\le B .
$$

We claim some listed $i,k$ satisfy

$$
 P_i<k\le P_i+P_{i+1},\qquad P_i\le 3D .
$$

Indeed $P_0\le 3D<K_0$. Given $P_i<K_i$, take $k=K_i/2$ if $P_i<K_i/2$, and $k=K_i$ otherwise. If the two windows together do not supply $k$ passes, then $P_{i+1}<k-P_i\le K_i/2=K_{i+1}$. Failure at every stage would give $P_{j+2}<1$. Also $K_i\le 2D$ for $i\ge 1$, proving the claim.

Thus the $k$-th pass starting in window $i$ occurs in window $i+1$, so the delay $u$ from this test is at least $4D-P_i\ge D$ and less than $8D$. Since $Y>x\ge 8D$, the reset occurs with $Y-u$ letters remaining. This value is in the listed range and is at most $x$ because $Y\le B<A+D$. Choosing $r=Y-u$ gives rejection.

### Counting

There are $O(N)$ preliminary factors and special guesses. At scale $2^j=D$ the block single-gate and second-gate position lists each have length $O(M+D)$ per block (per bit test for the second gate). The halving lists have $O(D(j+1))$ entries per block per bit test. There are $O(d/D)$ blocks, of which at most sixteen use $M=h$; all others have $M=O(D(j+1))$. Thus, including all bit tests, the cost of the scale is

$$
 O\big((h+d(j+1))\log N\big).
$$

Summing over the $O(\log N)$ scales proves the claimed $O(N\log^3 N)$ uniform bound. The choices depending on a particular word were used only to find a rejecting factor within the lists, each of which is fixed in advance and consists solely of supersets of the language.

### Appendix D.1 conventions (v1)

For clarity on boundary cases, here are the precise choices relative to Spenner's Appendix D.1. The dotted automaton stays at $q_{n+1}$ on all letters (interpreting $n$ there as the longest accepted length). In the double-dotted construction we need witnesses $j_{\sigma}'$ only for letters good at step $j$, not for every letter of $\Sigma$. We group by $b=j_{\sigma}'-1$ and test $\delta(b,a)\ge j$. If $j_{\sigma}'=j-1$, the two conditions at $j-2$ would overlap and $q_{j_{\sigma}'}$ is deleted: the transition **loops at $j-2$ on failure and goes to $j$ on success**.

We do not invoke the four primed constructions. In the first, the advancing line for $k-1\le j<n$, $\sigma\in\Sigma_\tau$ should read $q_{j+1}$ rather than $q_j$ for the stated counting argument. Also, in the fourth, the estimate claiming $m-x\ge n+2$ should not be used when $d=n-1$, $\lvert u\rvert=1$, $b=1$ (notation local to that construction): the first and last letters of $u$ then coincide, the displayed cardinality estimate uses a length of $-1$, and $\lvert u\rvert_{\Sigma_\tau}=0=n-d-b$ while $m-x=n$. Our no-wait or single-gate argument covers $h=1$ directly: when needed, $k=n$, so release and reset are the same transition.
