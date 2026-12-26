# Exact scores for mixtures of Johnson layers

This answers the geometric optimization in [Open Problem 4.2(1) of liyunyi's Johnson-scheme paper](https://github.com/earthking11/aimath/blob/5e7a16f07fa1a1c178b95ba7e44f6c8ca4e481f6/paper/johnson_phase_transition.tex#L444-L450). We give both the minimax formula written there and a variant in which different layers carry different multipliers. The single-layer average identity is due to that paper. The short additional step is that the averages for **every** layer can all be attained at the same placement.

## Problem and answer

Let $L\ge2$. Choose any nonempty $F\subseteq\{0,\ldots,L\}$. For each $s\in F$ allow every subset $S$ of size $s$. For unit vectors $p_1,\ldots,p_L$ define

$$
 B_S=\left\|\sum_{i=1}^L p_i-2\sum_{i\in S}p_i\right\|^2,\qquad
 \Delta_s=(L-2s)^2-L,\qquad l=-1/(L-1).
$$

The optimal worst-case **squared** score in arbitrary real dimension is

$$
 \max_P\min_{|S|\in F} B_S
  =\max\left\{L,\ \min_{s\in F}\frac{4s(L-s)}{L-1},\
                   \min_{s\in F}(L-2s)^2\right\}.
$$

The three candidates are realized as worst-case squared scores by an orthonormal family, a centered regular simplex and a collinear family, respectively. In particular, if some $\Delta_s<0$ and another $\Delta_t>0$, the answer is exactly $L$, and every optimizer satisfies $\|\sum_i p_i\|=\sqrt L$. For instance with $L=15$ and the two sizes $2,8$, the slopes are $106,-14$ and the best guaranteed norm is $\sqrt{15}$. The formula covers critical slopes and repeated or complementary sizes. Repeating a layer with positive multiplicity in a minimum leaves the answer unchanged.

## Proof and weighted variant

Put $c=(\|\sum_i p_i\|^2-L)/(L(L-1))$. It is the average off-diagonal inner product and lies in $[l,1]$. Within layer $s$, the average of $B_S$ is $L+\Delta_s c$. To see this, the expected product of two distinct signs is $\Delta_s/(L(L-1))$ by squaring their constant total $L-2s$. Thus at least one row on each layer scores at most its average.

Conversely the matrix $(1-c)I+c{\bf1}{\bf1}^{\top}$ is positive semidefinite throughout this interval. A realization as a Gram matrix gives unit vectors for which every score equals its layer average. Equivalently, put

$$
 p_i=\sqrt{1-u}\,q_i+\sqrt u\,e,\qquad
 u=\frac{1+(L-1)c}{L},
$$

where the $q_i$ form a centered regular simplex and $e$ is a perpendicular unit vector. In this representation the distance of each point from the centroid is $\sqrt{1-u}$, and the norm of the sum is $L\sqrt u$. These formulas identify the cap parameter explicitly.

Hence the optimum is the maximum over $[l,1]$ of $\min_{s\in F}(L+\Delta_s c)$. All the lines meet at $c=0$. On either side of zero the minimum is affine, proving the three-candidate formula. The two strict signs force $c=0$ at the optimum.

Now weight each squared score by $w_s$. Multiplying the *average* by $w_s$ is valid for every real $w_s$, even a negative one, since we take the minimum of the weighted scores. Set

$$
 A_s=w_s L,\quad D_s=w_s\Delta_s,\quad
 U_s=\max(A_s+D_s l,A_s+D_s).
$$

Then the optimum $Z$ is the smallest value among all $U_s$ and all

$$
 \frac{D_i A_j-D_j A_i}{D_i-D_j}\qquad(D_i>0>D_j).
$$

Indeed a desired level $z$ imposes $c\ge(z-A_i)/D_i$ on rising lines and $c\le(z-A_j)/D_j$ on falling lines. The individual ceilings enforce all endpoint and horizontal restrictions. The displayed crossings enforce precisely the remaining pairwise comparisons. Thus the optimal parameters form exactly the closed interval

$$
 \left[\max\left(\{l\}\cup\{(Z-A_i)/D_i:D_i>0\}\right),
       \min\left(\{1\}\cup\{(Z-A_j)/D_j:D_j<0\}\right)\right].
$$

For a nonnegative multiplier on the unsquared norm, square the multiplier in this formula and take the square root of the result. These are the best guarantees over placements. Individual profiles of tensor decomposition ranks require additional arguments.

## The minimum dimension for all unweighted mixtures

For the dimension parameter in [Open Problem 4.1](https://zenodo.org/records/25313109), take the least dimension of a placement attaining the unweighted score at the top of this note. Write $\Sigma=\sum_i p_i$ and $\ell=l=-1/(L-1)$. A layer is **flat** at a given placement if all its rows have the same squared norm.

Call the active layers with $\Delta_s<0$, $\Delta_s=0$ and $\Delta_s>0$
negative, critical and positive, respectively. We measure dimension in
real Euclidean space. The four cases below are disjoint.

| Active layers | Minimum dimension |
|---|---|
| No negative layer | $1$ |
| A negative layer, no positive layer | $L-1$ |
| Both signs, with $L\le3$ or some $0<s<L$ satisfying $2s\ne L$ | $L$ |
| Both signs, only endpoints and the balanced layer, $L\ge4$ | $1$ if $L=4$, otherwise $L-1$ |

**Dimension theorem.** This table is exact for every nonempty $F$. In the third case every optimum has
identity Gram matrix. If $F$ consists of a single negative layer, it forces the regular simplex.

### What one exchange detects

Let $G_{ij}=\langle p_i,p_j\rangle$.
Suppose a complete layer of size $s$ has equal scores in all rows.
Fix $i\ne j$ and put $d_k=\langle p_k,p_i-p_j\rangle$.
Comparing $T\cup\{i\}$ with $T\cup\{j\}$ gives
$$
 \langle\Sigma,p_i-p_j\rangle=2\sum_{k\in T}d_k
$$
for each $(s-1)$-set $T$ disjoint from $i,j$. When $2\le s\le L-2$,
exchanging just one member of $T$ shows $d_k=d$ for all $k\ne i,j$.
Since $d_i+d_j=0$,
$$
 \langle\Sigma,p_i-p_j\rangle=(L-2)d=2(s-1)d .
$$
Thus $d=0$ if $2s\ne L$. It also vanishes if the Gram row sums
$\langle\Sigma,p_i\rangle$ are constant. Constant row sums follow from
$\Sigma=0$, or from a flat singleton layer, including its complement.

If all such differences vanish, every off-diagonal entry has the same
value $c$ by symmetry. For $L\le3$ the same conclusion follows from equal
row sums alone, because at most one term remains after canceling $d_i+d_j$.

### The first three cases

If all slopes are nonnegative, identical vectors attain the optimum.

Suppose some slopes are negative and none are positive. A regular simplex
attains the optimum at $c=\ell$. If every slope is negative, the largest
slope determines the worst layer at that endpoint. Its average forces
$c=\ell$, hence $\Sigma=0$, and that layer must be flat. A negative
layer is internal ($2\le s\le L-2$) unless $L\le3$. The exchange argument
therefore forces the simplex, of rank $L-1$.

If a critical layer also occurs, the optimum equals $L$, its critical
layer is flat and a negative layer enforces $c\le0$. Every internal
critical layer is unbalanced, so the Gram matrix has constant off-diagonal
entry $c$. Its restriction to the zero-sum subspace is $(1-c)I$,
giving dimension at least $L-1$.

The only possible critical singleton layer or its complement has $L=4$.
Now the negative layer is $s=2$. The singleton layer forces equal row
sums, and the three balanced rows
$$
 \Sigma-2(p_1+p_j),\qquad j=2,3,4
$$
are mutually orthogonal. To see this, equal row sums and the unit diagonal
give $G_{ij}=G_{kl}$ for opposite pairs. The inner product of two displayed
rows is a difference of squared distances between opposite pairs and is
zero. All three squared norms are at least 4, giving the required lower
bound of three dimensions.

When both signs occur, $c=0$ at the optimum. Every layer then has average $L$ and minimum at least $L$, so every layer is flat.
An unbalanced internal layer forces all off-diagonal entries to be zero.
A singleton or its complement does the same in combination with any
internal negative layer. For $L\le3$ the negative layer gives the
constant row sums directly. Thus the third case has minimum dimension
$L$, attained by an orthonormal basis.

### The exceptional strict mixture

Here $L$ is even, $F$ contains $L/2$ and at least one endpoint, and
there are no other layers. At $L=4$ the one-dimensional signs
$(-1,1,1,1)$ attain all required squared scores of 4.

Let $L\ge6$ be even. The balanced exchange relation gives an additive
form for every optimal Gram matrix. Set
$$
 a_i=\frac{\langle\Sigma,p_i\rangle-1}{L-2}.
$$
Then $\sum_i a_i=0$ because $\|\Sigma\|^2=L$, and for distinct $i,j,k$
the exchange relation implies $G_{ki}-G_{kj}=a_i-a_j$.
Subtracting $a_i+a_j$ from $G_{ij}$ leaves a common off-diagonal
constant, which must vanish by the row sums. Cauchy–Schwarz gives
$$
 a_i\le\frac{\sqrt L-1}{L-2}<\frac12.
$$
For $\sum_i x_i=0$ this yields
$$
 x^\top Gx=\sum_i(1-2a_i)x_i^2 .
$$
The form is positive definite on the zero-sum subspace, so the rank
is at least $L-1$.

For attainment, take a unit vector $e$ and a centered regular simplex
$q_2,\ldots,q_L$ in its orthogonal complement of dimension $L-2$.
Put $t=1/(\sqrt L+1)$ and take
$$
 p_1=e,\qquad p_i=t e+\sqrt{1-t^2}\,q_i \quad(2\le i\le L).
$$
Their sum is $\sqrt L\,e$. All balanced rows have equal norm by symmetry
and reversal, so their common squared norm is $L$ by the single-orbit
identity. This construction has dimension $L-1$.

## Verification and credit

The two files below are independent of the author's code. They use
Mathlib's real inner product spaces. The orbit mean has a new proof
by permutation invariance and a calculation with the all-ones matrix.
The original theorem and author are credited in the file header.

* [JohnsonMix.lean](JohnsonMix.lean) contains `orbit_sum`,
  `equicorrelated`, `unweighted_maximum`, `unweighted_norm_maximum`,
  `mixed_centroid`, `weighted_maximum`, `weighted_norm_maximum` and
  `optimal_correlations`. The last theorem gives the exact range of
  possible correlations of actual optimizers. The degenerate input
  statements are `empty_layers` and `tiny_maximum`.
* [JohnsonRigidity.lean](JohnsonRigidity.lean) imports the first file.
  It proves `single_layer`, `subcritical_shape`, `mixed_orthonormal`,
  `strict_dimension` and `all_dimensions`, including the four-vector
  exception and a construction in $L-1$ coordinates for the larger
  exceptional families.

The namespace is `JohnsonMix` throughout. A guarantee is a lower bound
on every applicable row. An `IsGreatest` statement simultaneously
proves an upper bound and attainment. The dimension statements use
`IsLeast` over dimensions of realizations of the optimal squared
guarantee. Squaring preserves the order of nonnegative lengths.
The classification in this note treats the unweighted objective. The [weighted spectrum and exact algorithm](WeightedDimensions.md) treat the minimum dimension with nonnegative multipliers.
These conclusions apply to unions of complete layers. Proper subsets
of a single layer require separate hypotheses.

Run `lake build TensorCutDesigns` from the repository root. The theorem
`JohnsonMix.all_dimensions` uses only `propext`, `Classical.choice` and
`Quot.sound`. The independent [rational check](verify_mixed_layers.py)
compares the score formula with all breakpoints of the affine envelope
in 6,096 examples. Run `python tensor-cut-designs/verify_mixed_layers.py`.

OpenAI Codex assisted with the mathematics and Lean proofs. This note
has not been independently peer reviewed.
