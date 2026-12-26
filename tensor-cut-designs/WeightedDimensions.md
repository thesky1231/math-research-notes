# Which dimensions can be necessary for weighted Johnson layers?

Fix $L\ge2$ unit vectors in a real Euclidean space of unrestricted dimension. For every $s$ in a nonempty $F\subseteq\{0,\ldots,L\}$ impose the complete layer of all $s$-subsets. Give each such layer a nonnegative multiplier $w_s$. We maximize

$$
 z=\min_{|S|\in F} w_{|S|}\left\|\sum_{i=1}^L p_i-2\sum_{i\in S}p_i\right\|^2.
$$

For any one instance let $D^*$ be the **least dimension** in which this maximum is attained. We study how $D^*$ varies over all choices of $F,w$. Multipliers on ordinary lengths should first be squared.

## The dimension spectrum

**Theorem.** The possible values of $D^*$ are precisely

* $\{1,L-1,L\}$ when $L$ is odd,
* $\{1,2,L-1,L\}\cup\{L/2+2,\ldots,L\}$ when $L$ is even.

Every allowed value occurs with **at most three layers and strictly positive rational weights**. For $L=2,3,4$ every dimension from $1$ to $L$ occurs. For $L=10$ the list is $1,2,7,8,9,10$. In particular a placement in six dimensions attaining the unrestricted optimum for a ten-point instance guarantees a placement in at most two dimensions attaining the same optimum.

Lean proves the spectrum and the three-layer statement with positive real multipliers. The explicit formulas for those multipliers also show their rationality. This is an extension of the [score and unweighted dimension results](MixedLayers.md), motivated by [liyunyi's question about mixtures](https://github.com/earthking11/aimath/blob/5e7a16f07fa1a1c178b95ba7e44f6c8ca4e481f6/paper/johnson_phase_transition.tex#L444-L450) and [the minimum-dimension question](https://zenodo.org/records/25313109). The question there distinguishes layer multiplicities in a sum from a minimax objective over the included sizes. Here a multiplier acts inside the minimum. No tensor-rank theorem is used.

## Why most small dimensions are excluded

Use $Z$ for the optimal squared score. The Gram matrix $G$ of a placement has diagonal one, is positive semidefinite (PSD) and has rank equal to the dimension of its span. Conversely every such matrix can be realized by unit vectors in its rank. Write

$$
 \Sigma=\sum_i p_i,\qquad
 c=\frac{\|\Sigma\|^2-L}{L(L-1)},\qquad
 \ell=-\frac1{L-1},\qquad \Delta_s=(L-2s)^2-L .
$$

As [proved for the score](MixedLayers.md), $Z$ is the maximum on $[\ell,1]$ of the lower envelope of $w_s(L+\Delta_s c)$. We call a layer **tight** if its line equals $Z$ at the placement's $c$. Every row of a tight layer with positive multiplier has squared length $Z/w_s$, since the average attains the lower bound. We call this equality of row lengths flatness.

A zero weight makes every placement optimal. If $c=1$ is optimal, identical vectors suffice. Exclude these cases and take $L\ge5$. At every optimum there must be a tight layer with $\Delta_s\le0$. Otherwise a small increase of $c$ would improve the minimum, since there are only finitely many lines and $c<1$. This layer is interior, $2\le s\le L-2$.

The [exchange argument](MixedLayers.md#what-one-exchange-detects) shows that if $2s\ne L$, all off-diagonal entries of $G$ equal $c$. This already gives rank at least $L-1$ because $c<1$. It proves the exclusion for odd $L$. In the remaining case write $L=2m$ and consider a flat balanced layer.

### Additive form of the balanced Gram matrix

Fix distinct $i,j$. For all $k$ outside this pair, exchange gives

$$
 (L-2)(G_{ki}-G_{kj})=\langle\Sigma,p_i-p_j\rangle.
$$

Consequently for $i\ne j$ one has

$$
 G_{ij}=1-\frac{b_i+b_j}{2},\qquad
 b_i=1-2\frac{\langle\Sigma,p_i\rangle-1-Lc/2}{L-2},\qquad
 B=\sum_i b_i=L(1-c).
$$

Indeed the given $b_i$ make the difference identity hold, so the two off-diagonal arrays differ by a single constant. Summing their entries fixes that constant to zero. In particular $B>0$. Write $G(b)$ for this matrix with unit diagonal. For $t=L-2|S|$ direct expansion gives

$$
 B_S=\left\|\Sigma-2\sum_{i\in S}p_i\right\|^2
 =t^2-(t-1)B+2t\sum_{i\in S}b_i. \tag{1}
$$

Complementary sets have identical squared lengths. On the balanced layer (1) equals $B$, and on the empty set it equals $L^2-(L-1)B$.

### Rank and concentration

For $x\in\mathbb R^L$ put $u=\sum_i x_i$ and $y_i=x_i-u/2$. For $L>2$ this change of variables is invertible, because $\sum_i y_i=-(L-2)u/2$. Then

$$
 x^\top G(b)x=\sum_i b_i y_i^2+\frac{4-B}{(L-2)^2}\left(\sum_i y_i\right)^2. \tag{2}
$$

If no coordinate vanishes, the matrix in (2) is an invertible diagonal matrix plus a matrix of rank at most one. Thus its rank is at least $L-1$. If $b_j=0$, replace $y_j$ by $\sum_i y_i$ as an independent coordinate. The form becomes diagonal. It is PSD precisely if all $b_i\ge0$ and $B\le4$. In that case

$$
 \operatorname{rank}G(b)=|\{i:b_i>0\}|+\mathbf 1_{B<4}. \tag{3}
$$

Suppose $m\ge3$ and an optimum of dimension at most $m+1$ exists. Since $m+1<L-1$, (3) applies and there are at least $m-1$ zero coordinates. For every $1\le k\le m-1$, the worst row of size $k$ in (1) has subset sum zero. This follows from $t>0$ and the supply of zero coordinates. Concentrate the entire mass $B$ on a single coordinate. All these worst rows retain their values. The balanced layer and the endpoints only see $B$. Complementation takes care of larger sizes. By (3) this new PSD realization has dimension at most two. This proves the gap.

## Realizing every allowed dimension

The [unweighted classification](MixedLayers.md#the-minimum-dimension-for-all-unweighted-mixtures) gives $1,L-1,L$ from $\{0\}$, $\{\lfloor L/2\rfloor\}$ and $\{0,1,\lfloor L/2\rfloor\}$, respectively.

For $L=2m\ge4$ choose $B=2$ or $4$. Use the endpoint and balanced layers with

$$
 w_0=\frac{B}{L^2-(L-1)B},\qquad w_m=1.
$$

Their mean lines have opposite slopes and meet at $c=1-B/L$ with score $B$. This is the unique optimal correlation. Whenever an added layer still permits score $B$, all optimal placements must have this same correlation and a flat balanced layer. Hence (1) applies. Taking $B=2$ and just the two layers, concentration on one coordinate yields rank two. By (2) and (3), rank one is impossible for this mass.

Now take $B=4$. To force any $m+2\le d\le 2m$, add the layer

$$
 k=2m-d+1,\qquad t=2m-2k,\qquad
 w_k=\frac{4}{(t-2)^2+8t/d}.
$$

Here $1\le k\le m-1$. By (2), PSD means $b_i\ge0$ and the rank is the number of positive coordinates. Formula (1) says that every $k$-subset must contain mass at least $4/d$. At least $d$ coordinates must therefore be positive, since otherwise $k$ zeros could be chosen. Equal mass $4/d$ on exactly $d$ coordinates meets every constraint. This proves both attainment and minimality.

For example $L=10$ and $(w_0,w_4,w_5)=(1/16,7/4,1)$ give $Z=4$ and $D^*=7$. In that example every optimal $G$ has the displayed form with total mass $4$ and every four coordinates carrying mass at least $4/7$.

## Computing the dimension for a specified instance

The spectrum above concerns which dimensions can occur. Here is a finite decision procedure for the value of $D^*$ for **given** weights. The [reference implementation](weighted_dimension.py) uses exact rational arithmetic.

Replace $s$ by $\min(s,L-s)$, retaining the smaller multiplier if two sizes coincide. Squared lengths are nonnegative, so this preserves every minimum. Obtain the optimal interval $I$ and value $Z$ from the [affine formula](MixedLayers.md#proof-and-weighted-variant). First check the following cases in order.

1. If $1\in I$, return 1. This includes every zero multiplier. From now on $Z>0$, since an orthonormal placement has positive score.
2. If $\ell\in I$, return $L-1$.
3. If $I$ has positive length, return $L$.
4. Otherwise $I=\{c\}$ is strictly interior. Return $L$ unless $L=2m\ge4$ and the set of **tight** sizes is precisely $\{0,m\}$. Only this last case needs the polytope test below.

Here are the justifications for steps 2–4. The common off-diagonal matrix at a feasible $c<1$ has rank $L-1$ at $\ell$ and rank $L$ in the interior, furnishing the upper bounds. At an optimal endpoint $\ell$ the vectors are centered. A tight layer of nonpositive slope exists and forces a common off-diagonal entry by the exchange argument whenever $L\ge5$. If there are multiple optimal correlations, some line must be horizontal and tight on the entire interval, since finitely many nonhorizontal lines cannot cover an interval at height $Z$. A horizontal line has an unbalanced interior size when $L\ge5$. Thus it forces a common off-diagonal entry at every optimum.

An isolated interior optimum requires both a rising and a falling tight line. A tight unbalanced interior layer already forces constant off-diagonal entries. A tight singleton layer forces equal row sums, which suffices in conjunction with a flat balanced layer. For $L\le3$ the only falling line is the singleton line and its flatness alone gives constant off-diagonal entries.

At $L=4$ the only falling size is 2 and the only horizontal size is 1. If $\ell$ is the sole optimum, centering and the tight balanced layer force the simplex. For an optimal interval of positive length, the singleton layer is flat. The three balanced rows up to reversal are mutually orthogonal by the [four-point identity](MixedLayers.md#the-first-three-cases). They are nonzero since the balanced layer must be present to exclude $1\in I$ and $Z>0$. Their inner products with $\Sigma$ vanish by equality of row sums. This gives dimension at least three, or four if $\ell\notin I$. In the isolated interior case, a tight singleton again forces constant off-diagonal entries by exchange with the balanced layer.

### The remaining polytope

Suppose only the endpoint and the balanced size are tight at the unique interior $c$. Then $B=L(1-c)>0$ is fixed. Sort $b_1\le\cdots\le b_L$, since the problem is symmetric. Include the constraints

$$
 \sum_i b_i=B,\qquad b_1\ge-2,\qquad
 \sum_{i=1}^k b_i\ge h_k=\frac{Z/w_k-t^2+(t-1)B}{2t}
 \quad (k\in F,\; 1\le k<m,\; t=L-2k).
$$

In this display $F$ is the set of reduced sizes. Sorted prefix constraints suffice by (1). PSD implies $0\le b_i+b_j\le4$ for distinct indices by the unit diagonal. Combining three pair bounds gives $b_1\ge-2$. The resulting polytope $P$ is bounded, since every coordinate is bounded below and the sum is fixed. The uniform point $b_i=B/L$ is feasible and positive definite (PD). The optimization is to minimize rank over the PSD points of $P$. Some points of $P$ can have indefinite matrices.

**Nonnegative supports.** The greatest possible number $r$ of zeros in a nonnegative point of $P$ is

$$
 r=\min\left(\{L-1\}\cup
 \left\{\left\lfloor\frac{kB-Lh_k}{B-h_k}\right\rfloor : h_k>0\right\}\right).
$$

The uniform point shows $h_k\le kB/L<B$. For any prescribed $r$ zeros, replacing the remaining coordinates by their average maximizes every sorted prefix sum. Hence the test is exactly $\max(0,k-r)B/(L-r)\ge h_k$ for every $k$, giving the formula.

* For $B=4$ return $L-r$ by (2).
* For $B<4$ and $r\ge2$ return $L-r+1$ by (3) and the rank bound in the absence of zeros. For $B<4$ and $r=0$ return $L$. Every point of $P$ then has only positive coordinates, since a segment from the uniform point to a point with a nonpositive coordinate would give a nonnegative point with a zero.
* For $B>4$ and $r\ge1$ return $L-1$. There is a non-PD point by (2), and the segment argument below gives a singular PSD realization. No PSD realization can have a zero coordinate.

**Vertex test.** In the remaining cases the rank is always at least $L-1$ at PSD points. If all vertices of $P$ are PD, so is their convex hull. Return $L$. If any vertex is not PD, the segment from the uniform point to that vertex first leaves the PD cone at a singular PSD matrix, by continuity of the smallest eigenvalue. Return $L-1$. The endpoint itself need not be PSD.

To test a vertex, use (2) and Sylvester's criterion. With $\lambda=(4-B)/(L-2)^2$, the leading determinants satisfy

$$
 D_0=1,\qquad D_j=b_j D_{j-1}+\lambda\prod_{i<j}b_i .
$$

This identity follows by expanding in the rank-one term. Any term taking two columns from that term vanishes. To enumerate vertices, partition the ordered coordinates into $a$ maximal constant runs. Besides the mass equality, $a-1$ independent tight prefix constraints determine their values. Include $b_1\ge-2$ as a prefix constraint. If these equations did not have full rank, a nonzero perturbation of the run heights in both directions would preserve feasibility for small enough steps, contradicting extremality. The enumeration can take exponential time. The algorithm returns the minimum rank, with a segment endpoint in cases that use interpolation. It does not compute irrational eigenvectors.

### When are three sizes necessary?

With only two distinct reduced sizes, the exceptional case consists exactly of the endpoint and the balanced layer. There are no other prefix restrictions. Thus $r=L-1$, and steps (2)–(3) of the matrix calculation yield $1$, $2$ or $L-1$ according as $B=4$, $B<4$ or $B>4$. All other cases of the algorithm give $1,L-1,L$. Consequently each allowed $D$ strictly between 2 and $L-1$ requires at least three distinct sizes. The three-layer construction above is sharp for each of those dimensions.

## Verification

The main Lean theorems [dimension_spectrum and three_layers_suffice](DimensionSpectrum.lean) quantify over actual finite-dimensional Euclidean placements. Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

* [BalancedGram.lean](BalancedGram.lean) proves the PSD and rank tests at a zero coordinate and the singular-segment argument.
* [BalancedSpectrum.lean](BalancedSpectrum.lean) proves the support and concentration results.
* [WeightedShape.lean](WeightedShape.lean) connects Euclidean placements to Gram matrices and realizes a PSD matrix in its own rank.
* [WeightedGap.lean](WeightedGap.lean) rules out the missing dimensions.
* [WeightedWitnesses.lean](WeightedWitnesses.lean) supplies the two- and three-layer constructions.

The exact decision procedure for given weights is a written proof and Python implementation. Its matrix lemmas are formalized. The full algorithm, including vertex enumeration, has no end-to-end Lean verification.

Run from the repository root with the pinned Lean version and Python 3.10 or later.

```sh
lake build TensorCutDesigns
python tensor-cut-designs/weighted_dimension.py 10 0=1/16 4=7/4 5=1
python tensor-cut-designs/verify_weighted_dimension.py
```

The verification script checks 8,174 unweighted families, 324 explicit constructions, and 180 weighted instances, including 1,245 checks of vertices by rational elimination on the original Gram matrices. These finite checks supplement the proofs.

OpenAI Codex assisted with the arguments, code and formalization for @thesky1231. This research note has not undergone independent peer review.
