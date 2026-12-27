# Mathematical research notes

Research on lattice geometry, graph counting, approximation algorithms and signed binomial representations, with proofs, Lean sources and independent numerical checks. These are AI-assisted research notes published by the GitHub account owner. Codex assisted with the mathematical arguments, implementations, formalization and prior-work searches. The notes have not undergone peer review.

For adaptations of Lean code from Left to Solve, see the [upstream license](attribution/open-math-agents/LICENSE) and [notice](attribution/open-math-agents/NOTICE). The source files identify the authors and adaptations.

## Common Beatty terms for $\sqrt2$ and $\sqrt3$

A [signed return criterion](beatty-returns/Returns.md) reduces the open oscillation problem for OEIS A346308 to two logarithmic tests. The Lean proof also gives a sufficient bounded-return condition for infinitely many exact zeros. A separate [integer certificate](beatty-returns/README.md) verifies a zero at index 113618062649113372595359009036 and discrepancies of $-191$ and $642$ at larger indices.

## Random rotations and intersections

[Angular budget tests](angular-budget/README.md) show why directional widths alone cannot solve the scalar drift problem. A second Lean identity recovers the harmonic correction from the costs of comparison with translated disks. A written example separates the second-step behavior of two smooth profiles with identical first-step widths.

## Positive Fibonomial polynomials

For every $m\ge 2$ the half-degree polynomial associated with the row of degree $2m$ has no integral root. The [Lean proof and short argument](fibonomial-rows/README.md) give one proof for all indices. A [second Lean theorem](fibonomial-rows/DyadicTriples.md) establishes irreducibility of the original rows for all degrees $6\cdot2^r$. The [factor-degree bounds](fibonomial-rows/DegreeGap.md) also give three criteria for prime half-degrees. An [odd-rank test](fibonomial-rows/OddRank.md) combines two modular constraints and proves further rows irreducible, including degree 40,895,488. The [binary divisor test](fibonomial-rows/BinaryOrders.md) gives a family of prime pairs that includes degree 802.

## The balanced multipartite graph coefficient

A [Lean proof and companion research draft](multipartite-at/README.md) study the Alon–Tarsi number for equal even parts. The formalized lower bound controls absolute Fourier mass. The separate product-cover argument treats cancellation in a range allowing the number of parts to grow quadratically with their size.

## Bounded representations by three signed squares

A [computer-assisted research draft](bounded-squares/paper/last-exception.pdf) with [full verification materials](bounded-squares/README.md) gives an argument that 6563 is the largest positive exception in A390380. It combines an explicit estimate using the external critical-line theorem for real quadratic fields with a finite sieve. The draft awaits independent review.

## Products with no isolated binary one

For each positive integer $x$ and every finite exclusion set $F$, there is a positive $y$ outside $F$ with $y\le84x^{11}(|F|+1)^{12}$ such that every set bit of $xy$ has a set neighbor. This gives a [growth bound for the greedy walk A289194](binary-products/README.md). The question of whether the sequence is a permutation remains open in this work.

## Minimum dimensions for cut families in tensor geometry

Two simple block designs can have the same parameters and optimal score while requiring very different Euclidean dimensions. A 15-point example with minimum dimensions 2, 4 and 14 has a Lean proof. An [infinite family](tensor-cut-designs/Intermediate.md) gives arbitrarily many distinct minimum dimensions with the same design parameters. For every nonempty union of complete Johnson layers we determine the optimum and the **least Euclidean dimension** that attains it. The score and correlation formulas allow arbitrary real multipliers on squared lengths. With nonnegative weights, we classify exactly which minimum dimensions occur and prove that [three layers suffice](tensor-cut-designs/WeightedDimensions.md) to realize each one. [Designs and certificates](tensor-cut-designs/README.md) · [Mixed layers](tensor-cut-designs/MixedLayers.md)

## Sun's central binomial residue problem

For a relative-density-one set of primes, **every** residue is attained modulo $p^2$. The [written density proof](sun-prime-squares/order-density.md) uses external theorems. The [Lean verification](sun-prime-squares/order-verification.md) retains two explicit analytic inputs. Coupled with existing Left to Solve proofs, the result bounds [exceptional composite moduli](sun-prime-squares/composites.md) up to $X$ by $O(\sqrt X\log\log X/\log^2 X)$.

For every prime $p$ the number of residue classes modulo $p^2$ missed by $\binom{2k}{k}+k$ within Sun's range is at most $19p^{19/12}$. The relative proportion missed therefore tends to zero. The Lean file also gives three sufficient conditions for full coverage. A [further asymptotic argument](sun-prime-squares/quotient-estimate.md) sharpens the exponent from $19/12$ to $25/18$ up to logarithmic factors. This last argument is only partially formalized. [Results, proofs and finite experiments](sun-prime-squares/README.md)

## Modular colorings of uniform hypergraphs

A finite obstruction on a single star excludes all integer-coefficient polynomial labels in Watro's simultaneous coloring question. For triples a quantitative obstruction still applies after discarding the edges meeting any fixed finite set of vertices. [Results and Lean proofs](baranyai-labels/README.md)

## Consecutive primes with equal largest factors after subtracting one

The adjacent primes 621605225034194501 and 621605225034194899 both have 199 as the largest prime factor of their predecessors. This gives an additional member of OEIS A105403 at index **15561657106282779**. Lean certifies the pair and proves the sequence contains at least six distinct indices, incorporating four terms from OEIS and a pair found earlier by @TerryFYL. [Proof, computations and attribution](prime-factor-indices/README.md)

## Hamilton’s third greedy bin on the square lattice

Every edge in the third greedy bin connects opposite colors of the square lattice. This proves Gordon Hamilton’s second conjecture for OEIS A382518 in the distinct-side convention of the Left to Solve statement. The Lean proof links the finite check through squared length 200 to five geometric cases covering every longer edge. It also constructs the greedy sequence and proves its uniqueness on positive indices. [Proof and verification](lattice-coloring/README.md)

The same rule gives an exact classification of bins 3 through 5 after the first two bins have been removed. The gaps in those three bins are $O(N^{1/4})$. Every positive bin occurs infinitely often. [Classification, gaps and lattice counts](lattice-coloring/DYADIC.md) · [General recurrence bound](lattice-coloring/RAMSEY.md)

## Labelled graphs with a prescribed number of edges and odd triples

Brendan McKay asks how to count labelled graphs by their edge count and the number of vertex triples inducing one or three edges. A recurrence computes the entire joint distribution in $2^{\lfloor n^2/4\rfloor}\operatorname{poly}(n)$ bit operations using $2^{\lfloor(n-1)^2/4\rfloor}\operatorname{poly}(n)$ space. Brute force examines $2^{\binom n2}$ graphs. The recurrence switches at one distinguished vertex and stores transformed crossing edges, retaining enough information to recover the original edge count. Lean proves that the transfer gives precisely the weighted sum over all labelled graphs. Lean also proves an individual coefficient counts the graphs with exactly the requested statistics and bounds the number of states and transitions in each layer. The bit-operation and memory bounds follow in the note. [Coefficient theorem](graph-counting/Coefficients.lean) · [Layer sizes](graph-counting/FrontierSize.lean) [Original question](https://mathoverflow.net/questions/194345/counting-labelled-graphs-according-to-sets-of-size-3) · [Proof](graph-counting/Proof.md) · [Lean counting theorem](graph-counting/GraphCounts.lean) · [Transfer recurrence](graph-counting/FrontierDecision.lean) · [Python](graph-counting/parity.py)

McKay also asks about separating all four possible triple types. A second recurrence computes that distribution with peak time $2^{\lfloor(n+1)^2/4\rfloor-1}\operatorname{poly}(n)$ for $n\ge1$. It applies the known line-graph path decomposition directly. The note gives a proof and the script checks every coefficient through six vertices. [Four-type recurrence](graph-counting/FourProfiles.md) · [Python](graph-counting/four_profiles.py)

## The ripping polynomial of an arbitrary tree

Roland Bacher asks how many permutations of the vertices of a tree preserve exactly $k$ edges. The polynomial of these counts determines the maximum edge overlap of two input trees via one polynomial-time transformation and one query. The known NP-hardness of tree similarity then implies that a polynomial-time algorithm returning all coefficients would imply $\mathsf P=\mathsf{NP}$. Computing the constant term alone remains an open part of the original question. [Original question](https://mathoverflow.net/questions/209368/counting-vertex-permutations-of-a-finite-tree-which-rip-all-edges) · [Written reduction and prior work](tree-ripping/Proof.md)

A strengthening shows that even the leading segment of depth $N^\varepsilon$ is NP-hard for every fixed $\varepsilon>0$, whereas any fixed number of leading coefficients can be computed in polynomial time. [Proof of both bounds](tree-ripping/HighCoefficients.md)

The Lean theorem proves that polynomial division recovers every hidden polynomial layer when their degree ranges are separated. Two further Lean modules construct the graph with pendant vertices and prove that every high coefficient comes entirely from core-preserving permutations. Lean also proves the maximum number of hits on the rectangle board and recovers the maximum overlap of the two input trees from the full-swap polynomial. The formula for all hit coefficients, the full factorization and the bit-complexity argument are proved in the note. [Graph separation](tree-ripping/GraphSeparation.lean) · [Leaf construction](tree-ripping/LeafDecoration.lean) · [Rectangle degree](tree-ripping/BoardDegree.lean) · [Maximum overlap](tree-ripping/Swap.lean)

A separate program obtains the required coefficients by enumerating spanning-forest types on two constructed trees of 14 and 64 vertices. [Lean decoder](tree-ripping/Decoder.lean) · [Python checks](tree-ripping/check_reduction.py)

## Two dominating sets with an overlap penalty

Given a graph, select two dominating sets to minimize the sum of their sizes plus the size of their intersection. A deterministic rounding algorithm achieves ratio $H_{2(\Delta+1)}+1$ for maximum degree $\Delta$, where $H_j$ is a harmonic number. The leading logarithmic term is optimal under the usual P versus NP assumption. The proof credits the original twin construction for the hardness direction. Lean checks the local rounding costs, miss-probability product bound and final approximation inequality. The note gives the full derandomization proof. A reference implementation accepts a JSON graph and checks a fractional LP optimality certificate and returns both sets. [Original question](https://math.stackexchange.com/questions/4781908/is-there-an-algorithm-for-this-variant-of-the-dominating-set-problem) · [Proof and algorithm](dominating-pair/Proof.md) · [Lean](dominating-pair/Rounding.lean) · [Python](dominating-pair/approximate.py)

## Signed Pascal representations of Fibonacci numbers

Let $a(n)$ be the fewest signed entries in Pascal row $n$ that sum to the Fibonacci number $F_n$. On each parity separately, arbitrarily large rows require more entries than any given constant times any fixed power of the logarithm of the row number. The proof quantifies an earlier lower bound of @connoranderson using a choice of repunit length that depends on the split prime. The linear upper-bound conjecture is still open. [OEIS A399743](https://oeis.org/A399743) · [Earlier repunit bound](https://github.com/lefttosolve2/open-math-agents/pull/36770) · [Proof and attribution](fibonacci-cost/Proof.md) · [Lean](fibonacci-cost/HuberGrowth.lean)

## Structured blocks in Pierce expansions

For a Pierce expansion, a period in the quotient increments bounds the block length logarithmically. Controlled signs of higher differences give a binomial lower bound on the first remainder. If the two coordinates of sampled remainder pairs each follow an arithmetic progression, the last quotient is at least $2^N$ after $N$ such steps. The unrestricted conjecture remains open. [Theorems, verification and prior work](pierce/README.md)

## Reproduce the checks

Use Lean 4.33.1 with the mathlib revision in `lake-manifest.json`, and Python 3.10 or later. From the repository root run

```sh
lake exe cache get
lake build
python graph-counting/parity.py
python graph-counting/four_profiles.py
python tree-ripping/check_reduction.py
python tree-ripping/high_coefficients.py --verify
```

Run `python fibonacci-cost/check.py` for the independent A399743 build. It retrieves two pinned upstream inputs, verifies their Git hashes, then compiles and audits the new theorems.

The dominating-set test additionally uses SymPy 1.14.0. Install it with `python -m pip install sympy==1.14.0` and run `python dominating-pair/verify.py` to compare against exact optima on all labelled graphs through five vertices.

The parity script compares every coefficient through seven vertices with an independent Gray-code enumeration. At eight and nine vertices it checks the total count, the edge-count marginals, complement symmetry and the number of occupied cells. To print the four-type table for six vertices, run `python graph-counting/four_profiles.py --n 6`.
