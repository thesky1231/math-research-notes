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

## Verification and credit

[JohnsonMix.lean](JohnsonMix.lean) proves the mean identity, the simultaneous construction, the unweighted and weighted optima and the parameter interval. The file also treats empty families as vacuous inequalities and the zero- and one-point squared-score cases separately. It uses Mathlib with no external tensor theorems. Its comments identify the original single-layer result. OpenAI Codex assisted with the mathematics and Lean proofs. This note has not been independently peer reviewed.
