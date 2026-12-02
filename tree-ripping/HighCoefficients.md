# How much of the ripping polynomial is hard to compute?

Write $q=N-1$ for the number of edges of an $N$-vertex tree and $a_i$ for the number of its vertex permutations preserving exactly $i$ edges. There are two different complexity regimes at the leading end of Bacher's polynomial.

* For each fixed integer $k\ge0$, the coefficients $a_q,\ldots,a_{\max(0,q-k)}$ have an exact polynomial-time algorithm.
* For each fixed real $\varepsilon>0$, computing all coefficients of deficit at most $\lfloor N^\varepsilon\rfloor$ is NP-hard under a polynomial-time reduction with a single query. Here the deficit of $a_i$ is $q-i$. The hardness already holds for trees of diameter at least three.

The first assertion gives a direct algorithm for the top coefficients. The second gives a strengthening of the hardness reduction for the full polynomial. Neither assertion settles the complexity of $a_0$ alone. [Bacher's question](https://mathoverflow.net/questions/209368/counting-vertex-permutations-of-a-finite-tree-which-rip-all-edges) · [Full reduction](Proof.md)

## Fixed deficit

For $0\le j\le\min(k,q)$, delete exactly $j$ edges from the tree in all possible ways and keep all $N$ vertices, including vertices that become isolated. For each isomorphism type $F$ of the resulting spanning forests, let $m_F$ be its multiplicity. Compute

$$
B_j=\sum_F m_F^2\,|\mathrm{Aut}(F)|.
$$

To see what this counts, choose a vertex permutation and a subset of $q-j$ edges it preserves. The selected edges form a spanning forest. Their images form an isomorphic spanning forest of the original tree. Conversely, each isomorphism between such a pair of spanning forests is one permissible permutation together with its selected edges. Two isomorphic forests have exactly $|\mathrm{Aut}(F)|$ isomorphisms between them. A permutation counted by $a_{q-r}$ allows $\binom{q-r}{q-j}$ choices of selected edges. It follows that

$$
B_j=\sum_{r=0}^j\binom{q-r}{q-j}a_{q-r},\qquad
a_{q-j}=B_j-\sum_{r=0}^{j-1}\binom{q-r}{q-j}a_{q-r}.
$$

Forest isomorphism classes and automorphism counts can be computed in polynomial time. Root each component at its invariant center, splitting a central edge into two rooted halves in the bicentered case. A rooted tree is classified by the multiset of its children's types. Multiply the orders of their automorphism groups and a factorial for each multiplicity of identical children. At a central edge multiply by two when the two halves have the same type. Apply the same multiset rule to the forest's connected components. The total cost, including arithmetic on the counts, is bounded by $\operatorname{poly}(N)\sum_{j\le\min(k,q)}\binom qj$. Indeed, every $B_j$ counts at most $2^q N!$ choices.

Counting isomorphisms between subgraphs grouped by their type is also a feature of Ellis and Ferry's graph overlay polynomial. Their polynomial captures overlaps of two copies of a graph, and they derive formulas for the terms contributing to a sparse-graph variance. The fixed-deficit algorithm here applies spanning-forest counting and triangular inversion to Bacher's coefficients. [Ellis and Ferry, *Variance of the subgraph count for sparse Erdős–Rényi graphs*, §3](https://doi.org/10.1016/j.dam.2009.11.012)

The reference implementation returns the coefficients in descending degree. For instance, the 4-vertex path yields `[2, 10, 10, 2]`, accounting for all 24 permutations. Run `python tree-ripping/high_coefficients.py --verify` to compare the full vector with direct enumeration on every tree shape through seven vertices. It also checks narrow leading segments on a 400-vertex path and star and the leading coefficient of a 2,500-vertex path. [Python implementation](high_coefficients.py)

## A single query for a growing top segment

Use the construction in the full reduction with the same two input trees on $n\ge1$ vertices, the same core and $D=2n$. Its argument allows **any** integer $U>nD+2n$ as the smaller leaf-group size. There are $L=n(2U+D)$ leaves and $N=L+2n$ vertices. To recover the optimum one needs only the coefficients in degrees $L-nD$ through $q$. Thus the largest required deficit is

$$
q-(L-nD)=2n-1+nD=2n^2+2n-1 .
$$

Crucially, this number is independent of $U$. Fix $b\ge1$ with $1/b\le\varepsilon$, and take $U=(2n+2)^{2b}$. This satisfies the separation condition and gives $N\ge U$. The largest needed deficit $d$ satisfies

$$
d^b\le ((2n+2)^2)^b=U\le N .
$$

Consequently every required coefficient lies in the requested top segment. For fixed $b$ this tree and every auxiliary polynomial have size polynomial in $n$. Set every unreported coefficient below $L-nD$ to zero and apply the decoder starting at the top. The discarded part has degree below every division threshold. The decoded optimum decides the NP-hard two-tree similarity problem. This padding applies for every fixed positive exponent and yields a reduction to a **vector** of coefficients. For the oracle that returns one requested coefficient, the same construction gives a polynomial number of nonadaptive queries. [Two-tree similarity hardness](https://arxiv.org/abs/1802.08509) · [Lean padding inequalities](HighCoefficientPadding.lean)
