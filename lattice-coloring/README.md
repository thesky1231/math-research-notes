# The third greedy bin on the square lattice

Gordon Hamilton asked whether every lattice edge whose squared length enters the third greedy bin joins opposite colors of a checkerboard. We prove the assertion for every positive squared length using the greedy rule in the Left to Solve formalization. The definitions are reproduced under the upstream [Apache license and notice](upstream-license/). Each forbidden triangle is nondegenerate and has three distinct squared side lengths. Hamilton’s wording leaves the treatment of repeated side lengths implicit. His table puts squared lengths 1 and 2 in bin 1. Allowing the right isosceles triangle with squared sides 1, 1, 2 to block that bin would change the second term. Direct enumeration with three distinct lengths reproduces all 50 published terms. [OEIS table](https://oeis.org/A382518/b382518.txt) · [Revision history](https://oeis.org/history?seq=A382518&start=10) [Hamilton's OEIS entry](https://oeis.org/A382518) · [Formal definitions](https://github.com/lefttosolve2/open-math-agents/blob/b45d5688c7e3cd2466c35052bcd96c4714b73287/statements/oeis-a382518.lean)

A squared distance `a²+b²` is odd exactly when the displacement changes checkerboard color. For example, squared length 13 enters bin 3, and a displacement (3, 2) changes color. We construct the whole sequence by assigning each positive lattice length to its least admissible bin. Such a bin always exists because only finitely many smaller lengths have been assigned. This determines the sequence uniquely at every positive index. As a consequence, every odd lattice length enters one of the first three bins, and all lengths in bins numbered four and higher are even. [Lean corollaries](LatticeColoring/OddBins.lean)

## Further results

Among squared lengths that reach bin 3 or higher, the exact power of two dividing the length determines membership in bins 3, 4 and 5. Each of those bins meets every interval $(N,N+68\lceil N^{1/4}\rceil+200]$ for integer $N\ge 0$. Translated lattice windows give vector-density estimates. For arbitrary positive bin numbers a multicolor Ramsey argument gives a bound on the next occurrence. All of these results use the same triangle convention. [Dyadic layers, gaps and counts](DYADIC.md) · [Every bin occurs infinitely often](RAMSEY.md)

A [separate analytic draft](COUNTING.md) gives order-of-magnitude bounds for the number of **distinct** squared lengths in each of bins 3, 4 and 5, including intervals of width at least $64\sqrt Y$ starting at $Y$. The finite moment inequality has a Lean proof. The analytic sieve and its application to short intervals are paper arguments. [Direct enumeration and interval checks](check_layers.py) can be run with `python lattice-coloring/check_layers.py`, or with `--fast --limit 100000` using NumPy and Numba.

## Why a first even length cannot enter bin 3

Suppose that $n$ is the first positive even squared length in bin 3. Every smaller odd lattice length must have been accepted by bin 1, 2, or 3. To see this, if bin 3 blocked such a length, the three sides would all have odd squared length. Three points on a checkerboard cannot be pairwise of opposite colors.

The small cases through $n=200$ are checked directly. For a length larger than 200, rotate and reflect a displacement to $V=(x,y)$ with $0\le y\le x$. Then $x\ge11$ and $x+y$ is even. Use small points $P$ for which $|P|^2$ is already in bin 3. The constructions ensure that $|V-P|^2<n$ and that $0,P,V$ make a nondegenerate triangle with distinct side lengths. The squared length $|V-P|^2$ is odd, so it has a bin among 1, 2, and 3. It cannot be 3, since that would block $n$. This gives a two-color choice for each point $P$, according to the bin of $|V-P|^2$.

If $|P-Q|^2$ is in bin 1, then the two rays from $V$ to $P,Q$ cannot both be in bin 1 whenever their triangle is nondegenerate and scalene. The same implication holds for bin 2. Each row below lists two paths of three implications. If the first ray has color 1, follow the middle column. If it has color 2, follow the right column. Both paths return to their starting point after three forced changes of color, contradicting the starting color. The five rows partition the possible coordinates by the sign of $L=4x-6y-13$ and two line tests.

| Condition | Path when the first ray has color 1 | Path when the first ray has color 2 |
|---|---|---|
| `L>0`, `x=4y` | `(2,3), (2,−3), (4,3), (2,3)` | `(2,3), (4,−1), (4,−3), (2,3)` |
| `L>0`, `x≠4y` | `(3,−2), (2,−3), (5,−2), (3,−2)` | `(3,−2), (1,4), (4,1), (3,−2)` |
| `L≤0`, `2x≠3y`, `x≠y` | `(3,−2), (3,2), (4,−1), (3,−2)` | `(3,−2), (1,4), (4,1), (3,−2)` |
| `L≤0`, `2x≠3y`, `x=y` | `(3,2), (3,−2), (1,4), (3,2)` | `(3,2), (4,−1), (5,−2), (3,2)` |
| `L≤0`, `2x=3y` | `(2,3), (1,4), (4,3), (2,3)` | `(2,3), (4,−1), (4,−3), (2,3)` |

For example, in the first row the successive connectors in the middle column have squared lengths 36, 40, and 4. These are in bins 1, 2, and 1, respectively. The right column uses lengths 20, 4, and 40, in bins 2, 1, and 2. For each row Lean checks the determinants, strict length comparisons, and the implications at every allowed integer point. This rules out the least even counterexample.

## Finite certificate and sources

For an asserted obstruction to a bin, the table gives two explicit integer vectors and Lean checks their squared lengths and determinant. To certify an admissible bin, the verifier checks all pairs of its shorter lengths. If $a,b,c$ were a nondegenerate lattice triangle, $4ab-(a+b-c)^2$ would equal four times a nonzero integer determinant squared. For the finite rows used here, this necessary condition eliminates every remaining pair. The auxiliary Python checker enumerates lattice vectors directly and reproduces all 200 positive entries, grouping bins numbered four and higher.

The Left to Solve root asks for both of Hamilton’s conjectures together. Marcus Buffett’s earlier PR refutes the first conjecture using squared lengths 9, 16, and 25. Air-crypto reported direct enumeration through 2,000 in the project discussion. The result presented here addresses the second conjecture for all lengths. We found no earlier general proof in the OEIS entry, the project discussion, the associated pull requests or the literature searches we checked. Codex assisted in the proof search, formalization and numerical checks. [Earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/157660) · [Project discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a382518&since=0)

## Checking the result

From the repository root, run `lake build LatticeColoring`. The target prints the axiom dependencies of the main statements. Run `python lattice-coloring/check_certificate.py` for the independent enumeration through 200. [Main Lean theorem](LatticeColoring/ThirdBin.lean) · [Five geometric cases](LatticeColoring/BinPatterns.lean) · [Finite checker](LatticeColoring/Finite.lean)
