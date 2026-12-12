# Black wins the Gordon game at 29

In the cyclic Gordon game the counter starts at zero; a move adds
a new nonzero step and must land on an unvisited position. White
starts; whoever cannot move loses. Isbell's conjecture is that Black
wins for every prime order above five. See Tong Niu,
[The Gordon game of a group of order at most 22](https://arxiv.org/abs/2612.15582v1),
Conjecture 1 and §5. Niu reports a Black win at 23 by solver agreement,
without a witness or count of winning replies there, and rules out affine
replies in a finite range.

We establish the **next prime case**: in $\mathbb Z_{29}$ Black wins
by answering any opening step $x$ with $-2x$ and following the strategy
below. We also prove that at 23 **every** legal opening exchange wins
for Black. These are exact finite computations. Separately, we show
that no fixed function of the last White step alone can prescribe
even three legal Black replies uniformly over all plays at any prime
order from 11 on. That obstruction is formalized in Lean. The general
conjecture remains open.

## A winning strategy at 29

Multiplication by any nonzero residue takes plays to plays bijectively
and preserves termination. Normalize the opening to step $1$.
Black plays $27=-2\bmod 29$, reaching $28$. The legal White third
steps are $3,\ldots,26$ and $28$: steps $1,27$ are spent and
step $2$ would return to position $1$. It is enough to beat **each**
of these 25 choices. The subsequent Black moves are not claimed to
follow any simple rule.

Run `python3 verify.py` with g++ (C++17 and OpenMP) to verify both
primes, or use `--only 29` for this proof alone. Verification at 29
is substantial; the default is two threads. For example, on a machine
with ten available cores the two parts can be run separately:

```sh
OMP_NUM_THREADS=10 python3 verify.py --only 29a
OMP_NUM_THREADS=10 python3 verify.py --only 29b
```

The upper strategy, `data/strategy29.xz`, decompresses to 1,802,389 bytes.
Traverse in preorder from just after $1,27$, using one byte (the actual
step) at every Black turn through ply twelve. At White turns visit
**all** legal children in order of increasing step. This gives
1,644,503 nodes after ply twelve, indexed also by the third step for
partitioning the computation.

For each such node, enumerate all legal White thirteenth steps.
Generate the rest of the strategy separately for each resulting board,
then check it before discarding it. To generate, maintain masks $A,B$
of unused nonzero steps and displacements to unvisited positions,
respectively. Try $d\in A\cap B$ in increasing order and recurse with

$$
A'=A\setminus\{d\},\qquad B'=\{b-d:b\in B,\ b\ne d\}.
$$

Retain the first successful child for Black but require all children
for White. A failed trial restores the write cursor. The lower tape
buffer suffices even during generation: at the first Black node there
are 15 unused steps; the White branching factors are at most
$14,12,\ldots,2$. Hence the number of simultaneous Black symbols is
bounded by $1+14(1+12(1+\cdots+4(1+2)))$, below two million.

**Why replay proves the claim.** Neither the upper search nor the lower
generator needs to be trusted. The replay tracks the absolute counter
$x$, visited positions $S$ and used steps $D$ (with zero also barred).
It checks $d\notin D$ and $(x+d)\bmod 29\notin S$ and inserts both the
step and the new position. In the code $r$ counts unused steps; odd
$r$ means Black to play. At each Black node the checker requires a
symbol and verifies its legality. At each White node it enumerates
all legal moves from these absolute sets. In particular only White
can be stuck at an accepted leaf. All tapes must be consumed exactly.
Induction on $r$ now gives a Black win at every accepted node, applying
the same argument at the join between upper and lower trees.

Here are the replay counts after the opening pair. The two parts
partition the tree by the third step; both check the entire upper
encoding but count only their own branches.

| Third step | Black choices | Terminal leaves |
| --- | ---: | ---: |
| 3 through 14 | 2,389,053,982 | 1,083,055,736 |
| 15 through 26, or 28 | 2,591,974,098 | 1,175,091,153 |
| Total | 4,981,028,080 | 2,258,146,889 |

Replacing the first Black choice on each of the 25 branches in turn
by the spent step $1$ causes rejection every time.

**Search note.** To find the upper tape we prioritized moves increasing
the number of ordered pairs of visited positions whose difference is a
used step. For each fixed nonzero used step, the number of pairs of
unvisited positions with that difference is $29-2|S|$ plus the number
of such pairs inside $S$, by inclusion-exclusion. Thus at fixed depth
the heuristic favors fewer potential legal transitions between
unvisited positions. The search also tried other choices when this
ordering failed. This was a way to find a witness, not a pruning
assumption in the replay.

## A three-reply obstruction

For each prime $p\ge11$, for **every** fixed function $f$ of the preceding
White step alone, White can make the prescribed Black step illegal by
Black's third turn. Here $f$ is arbitrary, not just affine, but must
apply from the first move against **all** openings. This leaves open
rules depending on time, the opening or the board.

The Lean theorem
[`IsbellGordonGamePrimes.noThreeReplies`](../../lean/Conjectures/IsbellGordonGamePrimes.lean)
formalizes this obstruction. Its `Next` and `Fifth` are the legal White
moves at plies three and five. In each case we exclude zero, the steps
already played, and displacements to earlier positions. The three
fields of `ThreeReplies` require the prescribed Black step to be
legal at each of plies two, four and six. The sharpness statements and
the finite search below are separate from this formalization.

Write $V=\mathbb Z_p\setminus\{0\}$. Suppose $f$ works for three replies.
For $x\in V$ we have $f(x)\in V$, $f(x)\ne\pm x$; put $q(x)=x+f(x)$.
After the pair starting with $x$, exactly the following nonzero White
steps are forbidden:

$$
F_x=\{x,f(x),-f(x),-q(x)\}.
$$

We use a blocking observation. Suppose $z\ne x,f(x)$ is nonzero and
$f(z)$ is either $x$ or $f(x)$. White cannot be allowed to play $z$
after this pair, so $z\in F_x$. Nor can White be allowed to play $z$
after two pairs starting with $x,y$ for any $y\notin F_x$. If
$y\ne z$ and $f(y)\ne\pm z$, the step $z$ is unused and cannot land
on either of the last two positions. It must land on $0,x$ or $q(x)$,
so

$$
q(y)\in\{-q(x)-z,-f(x)-z,-z\}.
$$

**Injectivity.** If distinct $x,z$ satisfy $f(x)=f(z)=u$, then
$z\in F_x$ and $z\ne\pm u$, giving $z=-q(x)$. Thus each fiber
has size at most two and $F_x=F_z=\{x,z,u,-u\}$.
For $y$ outside this set, blocking gives $q(y)\in\{x,-z\}$
unless $f(y)=\pm z$. Swapping $x,z$ gives $q(y)\in\{z,-x\}$
unless $f(y)=\pm x$. These sets are disjoint, so
$f(y)$ must be one of $\pm x,\pm z$. But $f(y)=x$ would repeat
the opening step after the pair at $x$, and likewise $f(y)=z$
after the pair at $z$. Thus all but at most
four inputs map to $-x$ or $-z$, giving $|V|\le4+2+2=8$, impossible.

**Involution.** Now $f$ is bijective. For each $t\in V$ take
$h$ with $f(h)=-t$. Any $y$ with $q(y)=t$ lies in
$F_h=\{h,-t,t,t-h\}$, else Black lands on $h$.
The value $y=t$ is impossible, and $y=h$ requires $h=2t$,
when $t-h=-t$. Thus each $q$-fiber has size at most two;
if size two, it includes $-t$.

Suppose $d=f(c)$ and $u=f(d)\ne c$. Then $c\in F_d$
since Black cannot repeat $d$, so $c=-u$ or $c=-d-u$.
For any $y\notin F_d$ with $f(y)\ne\pm c$, blocking gives
$q(y)\in\{-c,-c-u,-c-d-u\}$, one of which is zero.
Outside $F_d$ at most two inputs map to $\pm c$ under $f$.
Of the other inputs, at most one has $q(y)=-c$: a fiber of
size two would include $c$, already in $F_d$. At most two more
can have the remaining nonzero displacement.
Thus $|V|\le4+2+1+2=9$, impossible.

**Pair structure.** Now $f$ partitions $V$ into pairs. Let
$T=q(V)$. For every $t\in T$, its fiber consists of a full pair,
so one member must be $-t$. The pair is therefore $\{-t,2t\}$.
If $-t\in T$ too, the line of steps $2t,-t,-2t,t$ forces Black
back to zero: the first three positions $2t,t,-t$ are distinct nonzero.
Therefore $T,-T$ partition $V$ by size. Since $-T,2T$
also partition $V$, we have $2T=T$.

Choose $a,b\in T$ with $a+b\notin T$: otherwise $T$ would be
closed under addition, hence contain zero by taking multiples.
Then $c=-a-b\in T$, and $a,b,c$ are distinct since $2T=T$ and
$T\cap(-T)=\varnothing$. By interchanging $a,b$ if necessary
assume $a\ne-3b$, as the two equalities together would imply
$8a=0$. Consider steps

$$
2a,\ -a,\ -b,\ 2b,\ -c,\ 2c.
$$

They are distinct and the even steps are the required replies.
The first four positions $2a,a,a-b,a+b$ are distinct and nonzero
since $a\ne\pm b$ and $b\ne0$. The fifth position $2(a+b)$
is nonzero, different from $2a$ and $a+b$, and differs from $a$
and $a-b$ since $a\ne-2b,-3b$. Black now returns to zero,
the final contradiction.

**Sharpness.** Two replies can be guaranteed for arbitrarily large
primes. Whenever the order of $2$ modulo $p$ is odd, the doubling orbits
on $V$ come in opposite pairs (an orbit cannot contain both signs).
Choose one orbit from each pair for $T$; now $2T=T$ and $-T=V\setminus T$.
Pair $-t$ with $2t$ for each $t\in T$. The first pair at $t$
is legal for $p>3$. Any legal next White step lies in a different
pair, say at $u$. Its mate is unused, and $t+u$ is neither $0$ nor
$t$, nor the first White position $2t$ or $-t$, since $u$ is neither
$t$ nor $-2t$. This works for infinitely many primes: for each odd
prime $k$, any prime divisor of $2^k-1$ gives order exactly $k$.

The lower cutoff is also sharp among primes above five. At $p=7$,
the replies for White steps $1,\ldots,6$ can be taken as
$2,4,5,1,6,3$, respectively. For the six openings the legal White
second steps are, respectively, $\{3,6\},\{5,6\},\{1,4\},\{3,5\},\{2,4\},\{1,2\}$.
In each of these twelve cases the prescribed reply
is legal and leaves no White move, by direct substitution.

## Every legal reply wins at 23

Again normalize the opening to step $1$.
Black's possible first steps are then $d=2,\ldots,21$.
Run `python3 verify.py --only 23` to generate and
replay twenty strategies, one per exchange.

The generator uses two masks: unused nonzero steps and displacements
from the current counter to unvisited positions. Initially after the
exchange they are the nonzero residues minus $\{1,d\}$ and
$\{-1-d,-d\}$ respectively. A legal step belongs to both masks;
remove it from the first and subtract it from every second-mask entry,
dropping zero. The search tries steps in increasing order and records
a tree in preorder: one step per Black node, branching over all legal
steps in ascending order at White nodes. It retains only the first
successful Black choice, rolling back a failed trial.

The proof rests on the separate replay, not on the search. It tracks
absolute positions and used steps, starting at $1+d$ with $0,1,1+d$
visited and $1,d$ used. At Black nodes it must read a legal step; at
White nodes it enumerates all steps by modular addition and checks every
legal continuation. Every edge consumes a new step, so this finite
recursion certifies by induction that each accepted subtree wins for
Black: only White can be stuck at a leaf. It rejects missing and trailing
symbols. Across the twenty trees it consumes 89,254,211 Black choices
after the openings and visits 41,835,606 terminal nodes. Replacing
the first recorded choice of each tree by the already used step $1$
causes rejection in all twenty cases.
