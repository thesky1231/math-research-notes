# Same design parameters, different optimal dimensions

We study the vector optimization behind the antipodal placement method in arithmetic tensor geometry. This note addresses [liyunyi's Open Problem 4.2](https://github.com/earthking11/aimath/blob/5e7a16f07fa1a1c178b95ba7e44f6c8ca4e481f6/paper/johnson_phase_transition.tex#L444-L450) on mixed Johnson layers and sparse designs, and the minimum-dimension question in [Open Problem 4.1](https://aixiv.online/pdf/2612.06502#page=7). We use the single-layer and design identities of that author.

**Main result.** Two simple block designs can have the same parameters, the same number of cuts, and the same optimal score, yet have minimum optimal dimensions **2** and **$v-1$**. This occurs for arbitrarily large $v$ with only $O(v^2)$ blocks. A finite instance has a complete Lean proof.

| Points $v$ | Block size | Number of blocks | Occurrences of each pair | Optimal norm | Minimum dimensions | Verification |
|---:|---:|---:|---:|---:|---:|---|
| 15 | 8 | 270 | 72 | 4 | 2, 4 and 14 | Lean kernel |
| 63 | 32 | 6,237 | 1,584 | 8 | 2, 8, 20 and 62 | Integer certificates and written proofs |
| $q-1$, $q=4^r,\ r\ge3$ | $q/2$ | $3(q/2+1)(q-1)$ | $3(q/2+1)q/4$ | $\sqrt q$ | $2$ and $q-2$ | Mathematical proof below |

The [intermediate dimension construction](Intermediate.md) gives arbitrarily many distinct least dimensions with **one fixed set of parameters** for each example. For sufficiently large $q=4^r$, each proper subfield of size $s$ yields dimension $(q-s)/(s-1)$. The table includes the additional examples at 15 and 63 points.

A second result gives the exact optimal score and the range of optimal centroid lengths for any mixture of complete layers. It includes arbitrary layer multipliers. [Mixed layers](MixedLayers.md) · [Weighted dimension spectrum](WeightedDimensions.md) · [Lean](DimensionSpectrum.lean)

## 1. What the dimension measures

Let $p_i$ be unit vectors in a real Euclidean space, one per point. Each block $B$ is a sign row, with $s_B(i)=-1$ on $B$ and $+1$ elsewhere. Define

$$
 V_B=\sum_i s_B(i)p_i,\qquad
 T(\mathcal B)=\max_{(p_i)}\min_{B\in\mathcal B}\|V_B\|.
$$

The maximum ranges over all finite dimensions. The least dimension attaining it is $D^*(\mathcal B)$. In the matching interpretation, each $p_i$ gives antipodal endpoints for an independent unit-rate wire. A block specifies which ends are reversed in a transversal cut. A strict common-width obstruction uses a placement with all these lengths above the proposed exponent. We determine **the dimension of this geometric test**. No assertion about the exact rank attained by unrestricted tensor algorithms is needed here.

A simple $2$-$(v,s,\lambda)$ design consists of distinct $s$-subsets with every pair in exactly $\lambda$ blocks. Put $\Sigma=\sum_i p_i$. For a uniformly chosen block, the mean of $s_B(i)s_B(j)$ at distinct coordinates is $((v-2s)^2-v)/(v(v-1))$, by the two incidence counts. Hence

$$
 \mathbb E_B\|V_B\|^2
 =v+\frac{(v-2s)^2-v}{v(v-1)}(\|\Sigma\|^2-v).
$$

This is the design version of the [single-layer identity](https://github.com/earthking11/aimath/blob/8a9667252e7c923843adc8fe4b151d13ac596ed2/paper/dimension_collapse_and_designs.tex#L405-L440). For $q=v+1$, $s=q/2$ it becomes $q-\|\Sigma\|^2/v$. The centered regular simplex gives squared norm $q$ on every row, by its off-diagonal inner product $-1/(v-1)$. Any optimum therefore has $\Sigma=0$ and every squared score equal to $q$. Since $v$ is odd, a centered placement of unit vectors on the real line is impossible. Thus $2\le D^*\le v-1$.

## 2. The base design and a planar certificate

For the general construction take $q=4^r$ with $r\ge3$ and let $X$ be the nonzero elements of $\mathbb F_q$. For each nontrivial additive character $h:X\to\{1,-1\}$ (restricted from the field), take its negative set $B_h$. These $v=q-1$ blocks form the classical Sylvester design. A nonzero linear functional on the underlying binary vector space is 1 at $q/2$ points. Two distinct nonzero points are linearly independent over $\mathbb F_2$, so $q/4$ functionals are 1 at both.

Choose an order-three multiplicative character $\chi$ on $X$ and set $p_x=\chi(x)\in\mathbb C\simeq\mathbb R^2$. It exists since $3\mid q-1$. Multiplication by a nonzero field element permutes the nontrivial additive characters transitively and rotates these vectors by a common phase. Indeed, the stabilizer of a nontrivial character is trivial since multiplication by $a-1$ is onto for $a\ne1$. Every row thus has the same norm. The vectors sum to zero, so this norm is $\sqrt q$ by Section 1. This is the standard flat-character mechanism for difference sets. We use it to preserve an optimal plane under many distinct relabelings.

In fact **each Sylvester design on $2^m-1$ points for $m\ge2$ has minimum dimension two**. Use any nontrivial multiplicative character in this argument. It applies in particular to the Fano complement at $m=3$, hence also to the Fano lines by reversing all signs. More generally a design on an odd number of points developed by translating one block in an abelian group has $D^*=2$ whenever $(v-2s)^2<v$. Any nontrivial character gives centering and equal row norms. This includes the classical Paley difference sets for prime powers congruent to 3 modulo 4.

To match the larger design below we need $N=3(q/2+1)$ disjoint copies of the base family. Permute the points independently inside the three phase classes of size $t=v/3$. Every new copy preserves the same planar witness. If a base block takes $h_i$ points of the $i$-th class, then

$$
 |h_i-q/6|\le\sqrt q/3 .
$$

Indeed the sum of phases over the block has absolute value $\sqrt q/2$. Fourier inversion on the three classes gives the displayed bound. When $q\ge64$, all three counts lie between $t/3$ and $2t/3$. The image of this block is uniform on at least

$$
 \binom{t}{\lfloor t/3\rfloor}^{3}\ge 3^{3\lfloor t/3\rfloor}\ge 3^{t-2}
$$

possibilities. The first inequality follows by forming disjoint triples and taking one point from each. After fewer than $N$ disjoint copies have been chosen, the probability of a collision in one more is at most $Nv^2/3^{t-2}<1$. The inequality holds at $t=21$ and the ratio decreases, since $v=3t$ and $N=9(t+1)/2$. We may continue to $N$ copies. This proves the dimension-two side.

## 3. A rigid design from swaps

Start again from the Sylvester blocks. For each $B_h$, also include all blocks

$$
 (X\setminus B_h)\cup\{j\},\qquad j\in B_h.
$$

These are distinct blocks of size $q/2$. For two different characters the intersection of their positive sets on $X$ has size $q/4-1$. Enlarging each by one point gives an intersection of size at most $q/4+1<q/2$ for $q>4$. An original block and an enlargement from a different character also intersect in at most $q/4+1$ points. Within one character distinctness follows directly. Invertible binary linear maps preserve the family and act transitively on ordered pairs of distinct points. Thus this is a simple 2-design with $(q/2+1)v$ blocks. The sign row of an enlargement is the negative of $h+2e_j$.

Suppose all its norms are at least $\sqrt q$. The base design forces $\Sigma=0$ and $\|V_h\|^2=q$. For $j\in B_h$ the enlargement gives

$$
 q\le\|V_h+2p_j\|^2=q+4\langle V_h,p_j\rangle+4 .
$$

All these inner products are at least $-1$, and their sum is $-q/2$ because $\sum_{j\in B_h}p_j=-V_h/2$. There are $q/2$ terms, hence **each is $-1$**.

For fixed $j$, pair $x$ with $x+j$ on $X\setminus\{j\}$. We claim

$$
 \langle p_x,p_j\rangle=\langle p_{x+j},p_j\rangle.
$$

For every nontrivial character $h$ the product

$$
 (h(x)-h(x+j))(\langle V_h,p_j\rangle-h(j))
$$

vanishes. When $h(j)=1$ the first factor vanishes, and otherwise the second does. Sum over $h$ and use $\sum_h h(x)h(y)=q\,{\bf1}_{x=y}-1$ to obtain the claim. [Lean propagation and rigidity](SparseDesigns.lean)

Take three relabelings of this enlarged family. Suppose that for every $j$ the union of the three corresponding perfect matchings is connected on $X\setminus\{j\}$. Then the off-diagonal entries in each row of the Gram matrix are constant. Centering forces the constant $-1/(v-1)$. The Gram matrix is the centered simplex matrix, of rank $v-1$. Thus $D^*=v-1$.

## 4. Simultaneous connectivity with no duplicate blocks

Take three independent uniform permutations of $X$. At fixed $j$, each permuted matching is a uniform perfect matching of the other $2m=v-1$ points. The three are independent for this $j$. No independence between different $j$ is required.

A disconnected union has a component of size $2a\le m$. For a specified set of $2a$ points the probability that a uniform matching preserves it is $\binom ma/\binom{2m}{2a}$, by counting unions of $a$ edges. The probability of failure at some $j$ is at most

$$
 (2m+1)\sum_{a=1}^{\lfloor m/2\rfloor}
      \frac{\binom ma^3}{\binom{2m}{2a}^2}
 \le (2m+1)\left(
 \frac{m}{(2m-1)^2}+\frac{2}{m(m-1)}+
 \frac{3}{(m-1)(m-2)}\right)<0.88 .
$$

Use the exact first term, then $\binom{2m}{2a}\ge\binom ma^2$. For $a\ge3$ there are at most $m/2$ terms, each at most $1/\binom m3$. The last expression decreases for $m\ge31$, and is below $0.878$ at 31.

The probability that two different copies share a block is at most

$$
 \frac{3((q/2+1)v)^2}{\binom v{q/2}}<0.01 .
$$

Use $\binom v{q/2}\ge 2^v/(v+1)$ and $v\ge63$. Hence some three relabelings are disjoint and simultaneously connected. Their union has exactly $Nv$ distinct blocks, and every pair is in $Nq/4$ blocks. The dimension-two family of Section 2 has the very same parameters. Both are proper subsets of the full layer.

## 5. How sparse can a rigid design be?

There is a general reason to expect quadratic size. Let $v\ge3$ and let a simple 2-design lie in the strict subcritical range $(v-2s)^2<v$. On symmetric matrices $H$ with zero diagonal and $H{\bf1}=0$, consider the linear tests $H\mapsto s_B^\top Hs_B$. The dimension of this space is $\binom v2-v$, since a relation on the row sums would give coefficients $c_i+c_j=0$ for all $i\ne j$, forcing every $c_i=0$. The sum of the tests vanishes on this space by the design identity.

If their common kernel contains a nonzero $H$, perturb the simplex Gram matrix by $tH$. On the centered subspace the simplex matrix is positive definite and $H$ is a nonzero traceless symmetric operator. Moving until the first eigenvalue reaches zero preserves all scores, the diagonal and centering while reducing rank. Conversely every optimal Gram matrix differs from the simplex matrix by an element of this kernel. Thus the kernel is zero exactly when $D^*=v-1$. In that case the number of blocks is at least

$$
 \binom v2-v+1.
$$

The construction therefore has the smallest possible **order of growth** for rigidity. The bound concerns the number of blocks and does not assert optimality of the leading constant.

## 6. Verification

The [15-point data](DesignData.lean) are integers. [Core15.lean](Core15.lean) checks the two sign cores and the matching paths. [Designs15.lean](Designs15.lean) checks the two design parameters, lack of duplicate blocks, planar certificate and transfer to the abstract rigidity theorem. [Dimensions15.lean](Dimensions15.lean) proves the common upper bound and both minimum dimensions. The explicit 15-point rigid family uses two enlarged cores and the low-dimensional family uses 18 base copies. The 63-point instance is reproducible with [verify_designs.py](verify_designs.py), using only the Python standard library.

Run from the repository root with the pinned Lean and Mathlib versions:

```sh
lake build TensorCutDesigns
python tensor-cut-designs/verify_designs.py
python tensor-cut-designs/verify_intermediate.py
```

The Lean statements for the small example have no tensor-price hypotheses. The general existence proof using random permutations, the character construction for arbitrary fields of order $4^r$, and the row-count lower bound are written arguments. The estimates here describe the geometric optimization, with [arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) providing the context. Our results are independent of the validity of that preprint.

For the classical character facts see [Evans, Hollmann, Krattenthaler and Xiang, Lemma 1.1 and Theorem 2.1](https://mathweb.ucsd.edu/~revans/EvansHollKrattXiang.pdf) and [the Paley difference-set parameters](https://math.nsc.ru/~vasand/Papers_eng/NaScRing.pdf#page=12). OpenAI Codex developed the mathematical arguments, formalization and verification with AI assistance on behalf of @thesky1231. This research draft awaits independent mathematical review.
