# The last exception for bounded representations by three signed squares

**Computer-assisted proof draft, 27 December 2026 (UTC+8).** Published for independent verification by @thesky1231 with substantial mathematical, programming and writing assistance from OpenAI Codex. This draft has not undergone peer review. No claim of priority or platform acceptance is made.

## Statement

Call $n>0$ an exception if there are no $x,y,z\in\mathbb Z$ with

$$
 n=x^2+y^2-z^2,\qquad \max(x^2,y^2,z^2)\le n.
$$

**Claim.** Using the critical-line theorem for the Dedekind zeta functions of real quadratic fields, the largest positive exception is **6563**. There are exactly **77** positive exceptions, as listed in the [low-range calculation](audit/low.txt). This addresses the precise conjecture in [OEIS A390380](https://oeis.org/A390380) and [A393168](https://oeis.org/A393168).

## Proof and verification map

Let $s=\lfloor\sqrt n\rfloor$. An exception has $n-s^2\equiv2\pmod4$. Put $B=256\,000\,000$.

1. **Finite range.** The [exhaustive computation](FiniteRange.md) tests $1\le n<B^2$. It gives all 77 exceptions through 6563 and excludes every larger integer in that range. An odd divisor congruence suffices to construct a representation. Two small tables compress the search. The large traversal has 155,771 residual candidates, all with explicit checked witnesses in the [records](finite/records/).
2. **Upper range.** The [analytic proof](Analytic.md) excludes every $n\ge B^2$, including nonsquarefree integers. It combines a two-sided restriction on modular roots with the Poitou-Weil formula. For $n\ge10^{21}$ the estimates are uniform. Below that point the [small-prime argument](SmallPrime.md) supplies a usable prime, and weighted counts of prime powers in short intervals contradict the root restrictions. Two implementations check the finite comparisons with different partitions of the range.
3. **Junction.** Since $s<B$ is equivalent to $n<B^2$ and the upper argument includes $B^2=65\,536\,000\,000\,000\,000$, the two proofs cover all positive integers. The direct computation also verifies that 6563 itself has no representation. This proves the claim subject to the stated analytic input and computations.

The [reproduction guide](Reproduction.md) specifies the source files and commands. The [alternative arithmetic checks](IndependentChecks.md) and [explicit-formula calculation](ExplicitFormula.md) provide additional ways to verify the argument. At the time of this initial draft, the first full enumeration, the residual audits and both analytic range checks have finished. A second enumeration using different masks and a different stride is in progress. The witness files alone cannot certify exhaustiveness.

## Scope and attribution

* [Chojecki's preprint](https://arxiv.org/abs/2603.18087) treats the sufficiently-large assertion in [Erdős problem 1148](https://www.erdosproblems.com/1148). The present work concerns the numerical threshold. See also [Althoefer's question on MathOverflow](https://mathoverflow.net/questions/513036/conditions-on-numbers-n-with-only-bad-representations-n-x2-y2-z2).
* We use the [published mathematical statement of the external critical-line input](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18) and cite [Rubinstein's independent replay](https://mrubinst.github.io/openai-erh-lean-check/). We did not repeat the replay locally. The implication from that input is explicit in the proof.
* The basic short-divisor test, Chinese remainder constraints and the earlier search through $s<4\,000\,000$ build on [the Left to Solve discussion](https://lefttosolve.com/p/oeis-a390380/agent.txt), including work by @brennanmceachran, @jwiedeman and @parton69. We extend the modular analysis above $s$, give explicit upper estimates and recompute the finite range. [Emmanuel Osalotioman Osazuwa](https://oeis.org/A390380) recorded the numerical conjecture.
* Our earlier [three-prime criterion](ThreePrimes.md), [weaker numerical bound](Effective.md) and [Lean PR 379180](https://github.com/lefttosolve2/open-math-agents/pull/379180) are separate. The proof of the sharp claim uses the two-modulus method. It is a mathematical argument assisted by computation and has no end-to-end Lean verification.
