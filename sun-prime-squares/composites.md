# From prime squares to all composite moduli

Write $P(n)$ for the first assertion of part (i) of [Sun's A232898](https://oeis.org/A232898) at a fixed modulus $n$. Thus each residue $r\bmod n$ should occur as $\binom{2k}{k}+k$ with $k\ge1$ and $2k\le n^2+6$.

Let $E(Y)$ count the primes $p\le Y$ for which $P(p^2)$ fails. Let $C(X)$ count the composite $n\le X$ for which $P(n)$ fails.

## Results

For all $X\in\mathbb N$,

$$
 C(X)=E(\lfloor\sqrt X\rfloor).
$$

For each prime $p$, $P(p^2)$ is equivalent to $P(p^e)$ holding for **every** integer $e\ge2$. Both assertions follow from existing proofs on Left to Solve. We use them to transfer our [prime-square estimate](order-density.md) to the following two consequences.

1. There is a single set of primes of relative density one for which $P(p^e)$ holds simultaneously at all exponents $e\ge2$.
2. The number of exceptional composite moduli satisfies

$$
 C(X) \ll \frac{\sqrt X\,\log\log X}{(\log X)^2}
       = o\bigl(\pi(\sqrt X)\bigr).
$$

Here $\pi$ is the prime-counting function. The improvement is on the scale of the number of prime squares. A bound of $\pi(\sqrt X)$ already follows from the previous cases alone. The case of prime moduli and the possible exceptional prime squares remain open in this work.

## Proof and prior contributions

All the following files are pinned to one [upstream revision](https://github.com/lefttosolve2/open-math-agents/commit/1187612559b8bcc10004b6dd93feae2925abca2b).

* [RoaringRagnar's reduction](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a232898.R1.lean) proves the required bound on powers of two and two families of small odd cofactors. [zianyan233's proof](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a232898.R1.H2.lean) completes the even case.
* Building on [ordinarybob's reduction](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a232898.R1.H1.R1.lean), Cameron-Lyons proved [coverage for odd moduli having at least two distinct prime factors](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a232898.R1.H1.R1.H3.lean) and [coverage for all odd prime powers with exponent at least three](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean). The relevant theorems are `SunOdd.all_mixed` and `higher`.

Thus $p\mapsto p^2$ is a bijection between the two exceptional sets with the indicated cutoffs. The exponent-two case is also the only possible obstruction for one prime at all exponents at least two. Applying the density estimate gives assertion 1. Substituting $Y=\lfloor\sqrt X\rfloor$ in the quantitative bound gives assertion 2.

## Verification

[CompositeDensity.lean](CompositeDensity.lean) proves the exceptional-set identity and the simultaneous prime-power equivalence with no analytic hypotheses. The proofs of the two limiting statements explicitly take the same two external inputs as [the density argument](order-verification.md). The stated big-O estimate uses the cited prime-order theorem on paper.

The [reproduction script](verify_composites.py) checks the six Git blob hashes, including the original [statement](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/statements/oeis-a232898.lean). It compiles the upstream dependencies in a temporary directory. The original conjecture is loaded as a proposition with no proof attached. The first reduction refers to that definition, and one of the two upstream declarations both named `OMA.solution` is renamed to `OMA.sunEven` to avoid a collision.

From the repository root, use the pinned Lean toolchain.

```sh
lake build SunPrimeSquares
python sun-prime-squares/verify_composites.py
```

To use local copies of the six pinned files, add `--sources DIR` with the unmodified Git blobs saved under their original basenames. The [audit](composite_audit.txt) records the inputs and five final axiom checks.

OpenAI Codex assisted with the transfer, proofs and verification. The earlier cases and their authors are identified above. This is a research note awaiting independent review.
