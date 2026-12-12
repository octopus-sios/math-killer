# A symmetric Hadamard matrix of order 6484

**Result.** There is a symmetric Hadamard matrix of order $6484=4\cdot 1621$.
This settles the $q=1621$ case of Problem 3 of
[Đoković, Kotsireas, Kumar, Ó Catháin and Seberry, *Skew and symmetric Hadamard matrices*](https://arxiv.org/abs/2612.12658v1)
(see the row for $v=1621$ in the appendix). It does not settle all prime powers $q\equiv5\pmod8$, or the smallest open case there, $q=269$.

The new input is a Hadamard matrix $K$ of order $1620$ with an involution acting freely on both row and column indices. This is precisely what the survey's Theorem 18 needs: ordering each set by representatives followed by their mates gives the block form

$$
\begin{pmatrix} P & Q \\ Q & P \end{pmatrix}.
$$

We obtain it from two sign functions with a **twisted** autocorrelation constraint, not by assuming a periodic Golay pair. We include the full lift, following [Kumar's construction](https://github.com/vatskishan03/Hadamard/blob/d885022144ba6bf4efa8315e14871a3736947527/symmetric/PERIODIC_GOLAY.md).

## The small certificate

Use the additive group $G=\mathbb F_3^4\times\mathbb F_5$ and the map

$$
\mu(a,b,c,d,e)=(-b,a,-d,c,2e), \qquad \mu^2=-I.
$$

Put $i=a+3b+9c+27d$ and $j=\min(e,5-e)$, using least nonnegative residues. Define $A(x)$ and $B(x)$ to be $+1$ when bit $i$ (least significant bit numbered 0) in the corresponding mask is set, and $-1$ otherwise.

| $j$ | $A$ | $B$ |
|---:|---:|---:|
| 0 | 1438659153089431056627570 | 2022376413073993661434321 |
| 1 | 2320047725885350093048213 | 1590276960696431757987814 |
| 2 | 551654328496667448216830 | 754294412639627167888938 |

Take $C=B\circ\mu$ and $D=A\circ\mu$. The finite identity used below is

$$
\sum_{f\in\{A,B,C,D\}}\sum_{x\in G} f(x) f(x+t)
=1620 [t=0].
$$

Here brackets are indicators. This can be checked directly: for each of the 405 shifts, form the componentwise sum modulo $(3,3,3,3,5)$ and accumulate the four sign products over the 405 inputs. The included verifier does exactly this. Equivalently, writing $F$ for the sum of the first two autocorrelations, $F(t)+F(\mu t)=0$ off zero. The search matched the contributions of $A$ and $B$ separately under this constraint, with the first four coordinates of each layer constant on orbits of size five away from zero.

## An involution on the Goethals–Seidel array

For $f:G\to\{\pm1\}$ write $[f]_{xy}=f(y-x)$, and let $R$ be the permutation $x\mapsto -x$. Using letters for the corresponding matrices, form

$$
M=\begin{pmatrix}
 A & BR & CR & DR\\
 -BR & A & -D^{\mathsf T}R & C^{\mathsf T}R\\
 -CR & D^{\mathsf T}R & A & -B^{\mathsf T}R\\
 -DR & -C^{\mathsf T}R & B^{\mathsf T}R & A
\end{pmatrix}.
$$

This sign convention is obtained from the survey's Goethals–Seidel array by swapping block indices 1 and 2 simultaneously in rows and columns and interchanging the names $B,C$. The matrix is Hadamard: diagonal blocks of $MM^{\mathsf T}$ equal $1620 I$ by the certificate, and cross terms cancel in pairs since group matrices and their transposes commute and $R[f]R=[f]^{\mathsf T}$.

Use block indices $0,1,2,3$ and bitwise XOR $\oplus$. Set $r=(1,-1,-1,1)$, $u=(1,1,-1,1)$ and

$$
\rho(i,x)=(i\oplus1,r_i\mu x),\qquad
\sigma(j,y)=(j\oplus2,-r_j\mu y).
$$

Both are fixed-point-free involutions by $\mu^2=-I$. Under this pair of permutations each original argument $z$ in a block of $M$ becomes $-\mu z$ for letters $A,B$, and $\mu z$ for $C,D$. The letters interchange $A\leftrightarrow D$, $B\leftrightarrow C$, so the function values are unchanged. The block signs change by the factor

$$
(-1,1,-1,1)_j = u_j u_{j\oplus 2}.
$$

Thus multiplying column $(j,y)$ by $u_j$ gives the required $K$, with $K_{\rho p,\sigma t}=K_{p,t}$.

## The lift to order 6484

Put $q=1621$, $m=q-1$, $X=\mathbb F_q^\times$, $W=\{\infty,0\}\cup X$. The number $q$ is prime (trial division through 40). Write $\chi$ for the quadratic character with $\chi(0)=0$. Then $\chi(-1)=1$ and $\chi(2)=-1$. On $X$ the maps $x\mapsto -x$ and $y\mapsto\tau y=2/y$ are fixed-point-free involutions. Relabel row and column pairs of $K$ respectively to intertwine these maps, giving

$$
K_{-x,\tau y}=K_{xy}.
$$

Write $j$ for the all-ones column on $X$ and $\chi$ also for the column of its values. Set $T_{xy}=\chi(x+y)$ and $Z_{xy}=[y=-x]$. The symmetric conference matrix

$$
N=\begin{pmatrix}
 0&1&j^{\mathsf T}\\
 1&0&\chi^{\mathsf T}\\
 j&\chi&T
\end{pmatrix}
$$

has $N^2=qI$: the character sum over the field vanishes, and
$\sum_z\chi(z+x)\chi(z+y)=-1$ for $x\ne y$, since $(z+x)/(z+y)$ for $z\ne-y$ runs through the field except 1. In particular

$$
T^2=qI-jj^{\mathsf T}-\chi\chi^{\mathsf T},\quad Tj=-\chi,\quad T\chi=-j.
$$

Swap the first two rows of $N$, negate the new second row, and replace each row $x\in X$ by $\chi(x)$ times the original row $-\tau x$. The result $V$ is symmetric: the bottom-right entries are $\chi(xy-2)$ and the two border columns there are $\chi,-j$. Thus $V^2=qI$. Its zero positions support the symmetric signed permutation $P$ swapping $\infty,0$ with positive signs and acting by $\tau$ with negative signs on $X$.

Set $p=(1,1)^{\mathsf T}$, $s=(1,-1)^{\mathsf T}$ and

$$
U=T\otimes pp^{\mathsf T}+Z\otimes ss^{\mathsf T},
\qquad
Y=[j\otimes p\mid \chi\otimes p\mid K\otimes s].
$$

These have only sign entries. Orthogonality of $p,s$ and the displayed identities give

$$
Y^{\mathsf T}Y=2mI,\qquad
U^2+2YY^{\mathsf T}
=2q I\otimes(pp^{\mathsf T}+ss^{\mathsf T})=4qI,\qquad UY=-2YP.
$$

For the last identity, $T$ exchanges $j,\chi$ with minus signs and $ZK$ exchanges columns of $K$ by $\tau$. Consequently

$$
H=\begin{pmatrix}
 U&Y&Y\\
 Y^{\mathsf T}&P+V&P-V\\
 Y^{\mathsf T}&P-V&P+V
\end{pmatrix}
$$

is symmetric, has only sign entries and has order $2m+2(q+1)=4q$. Its square is $4qI$: the two lower diagonal blocks are $2mI+2P^2+2V^2$, the block between them is $2mI+2P^2-2V^2=0$, and the other blocks follow from the identities for $U,Y$.

## Reproduction

Run `python3 verify.py` in this directory (Python 3.10 or later, standard library). Besides checking the autocorrelations and rejecting a one-sign mutation, it constructs all rows of $H$, checks symmetry and the sign alphabet, and checks every distinct pair of rows by exact Hamming distance.

## Lean 4 formalization

The complete construction and lift are formally verified in Lean 4 in [`lean/Conjectures/SymmetricHadamard6484.lean`](../../lean/Conjectures/SymmetricHadamard6484.lean) via `Symmetric6484.symmetric_hadamard_6484`, which proves the existence of $M : \mathrm{Fin}\,6484 \to \mathrm{Fin}\,6484 \to \mathbb{Z}$ with entries in $\{1, -1\}$, $M_{i,j} = M_{j,i}$, and $\sum_{\ell} M_{i,\ell} M_{j,\ell} = 6484\,\delta_{i,j}$.
