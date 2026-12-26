# Prime squares in Sun’s central binomial residue problem

**For a relative-density-one set of primes, every class modulo $p^2$ occurs.** The [order and density argument](order-density.md) gives at most $O(X\log\log X/\log^2 X)$ exceptional primes up to $X$. It uses external Weil and prime-order results, including the recent Dedekind-zeta theorem. The [Lean implication](order-verification.md) keeps a character-sum estimate and an order-distribution statement as explicit hypotheses. The proof permits exceptional primes.

The [composite-modulus consequence](composites.md) uses earlier proofs by other contributors. Among all composite moduli up to $X$, at most $O(\sqrt X\log\log X/\log^2 X)$ can fail. The same density-one set of primes works for every exponent $e\ge2$.

How many classes modulo $p^2$ can fail to occur as $\binom{2k}{k}+k$ in the interval $1\le k$, $2k\le p^4+6$? Write $M(p^2)$ for this number. For every prime $p$ the Lean proof gives

$$
M(p^2)^{12}\le 19^{12}p^{19}.
$$

The omitted proportion is at most $19p^{-5/12}$ and tends to zero along the primes. The [joint bound](joint-bound.md) improves the earlier estimate $M(p^2)^4\le 21000p^7$ using incidences in the plane and repeated central binomial values. For every prime $p\ge43$ all residues with upper digit $0$ or $(p-1)/2$ occur [unconditionally](edge-rows.md). **Full coverage for every prime square remains open.** The original [OEIS A232898](https://oeis.org/A232898) asks about all positive moduli. Here we treat the plus sign in the first sentence of part (i).

A [further written argument](quotient-estimate.md) bounds the number of omissions by $O(p^{25/18}(\log p)^{4/9})$. It uses irreducibility of collision curves for short prime differences, triangular averaging and Weil bounds. Lean verifies the polynomial interpolation obstruction and the finite projection inequality in that argument. The monodromy, exponential sums and final asymptotic estimate remain paper proofs.

For $p\ge43$, write $h=(p-1)/2$ and form a quotient set in the prime field,

$$
U_i=(2i+1)\binom{2i}{i},\qquad
Q=\{U_b/U_j:0\le b,j<h\}.
$$

Any one of the following conditions suffices for complete coverage modulo $p^2$.

* If $t$ nonzero elements are missing from $Q$, then $4t^2+5<p$ suffices.
* It suffices that $Q$ contain all nonzero squares.
* It suffices that $16$ have multiplicative order $h$ modulo $p$.

The implication from each condition is proved. The argument does not establish that either of the first two conditions holds for every prime, or that the third condition holds for infinitely many primes.

[The mathematical note](proof.md) gives the proofs, including a character argument for the shifted central binomial coefficients. [The standalone Lean file](A232898.lean) imports only Mathlib. The related [Left to Solve contribution](https://github.com/lefttosolve2/open-math-agents/pull/378414) contains the earlier sparse-candidate reduction and its analytic bound.

## Reproduction

The local verification used Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run these commands from the repository root.

```sh
lake build SunPrimeSquares
lake env lean sun-prime-squares/Audit.lean
lake env lean sun-prime-squares/AuditJoint.lean
lake env lean sun-prime-squares/AuditEdges.lean
lake env lean sun-prime-squares/AuditNoAffine.lean
lake env lean sun-prime-squares/AuditProjections.lean
lake env lean sun-prime-squares/AuditOrder.lean
python sun-prime-squares/verify_quartic.py --csv sun-prime-squares/quartic.csv
```

[Audit.lean](Audit.lean) prints the statements and audits 18 declarations. [The recorded output](audit.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The numerical checks are independent of the Lean proofs.

## Finite experiment

[verify.py](verify.py) uses Python 3.10 or later and NumPy. The recorded run used Python 3.13.17 and NumPy 2.5.5. From this subdirectory run `python verify.py` to reproduce and compare all rows of [quotients.csv](quotients.csv). A different range can be examined with `python verify.py --limit 25000`. To save a fresh table, add `--write-csv new.csv`.

For each prime $43\le p\le100000$, the program accumulates the quotients with $|b-j|\le D$ for successive $D$. Each row gives the first $D$ satisfying the indicated condition, followed by the number of missing nonzero elements after each positive $D$ through full coverage. The ranges below are finite.

| Condition for the restricted quotient set | Maximum first $D$ over 9,579 primes | First prime attaining that maximum |
|---|---:|---:|
| $4t^2+5<p$ | 7 | 28,657 |
| All nonzero squares covered | 20 | 78,653 |
| All nonzero elements covered | 20 | 78,653 |

The script also checks the four-digit indices from the reciprocal test by recomputing their central binomial coefficients from factorial products with factors of $p$ removed. Among the 54 odd primes through 257, it checks 1,061,792 successful witnesses. The restricted construction misses 30 digit pairs, all at primes at most 19. Those misses do not refute the original coverage assertion.

## Attribution

Zhi-Wei Sun posed the conjecture in [A232898](https://oeis.org/A232898). The p-adic lemmas used here are credited individually in the source. They come from the reductions by [@ordinarybob](https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.lean) and [@Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean). See [NOTICE](NOTICE) and [LICENSE](LICENSE).

OpenAI Codex assisted with the mathematical arguments, code, verification and exposition. This is an AI-assisted research draft awaiting independent review.
