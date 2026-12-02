# An additional index for OEIS A105403

The one-based prime index **15,561,657,106,282,779** is a member of A105403. Its prime and the following prime are

```text
p = 621605225034194501
q = 621605225034194899
```

Both predecessors have largest prime factor 199. The following are complete factorizations.

```text
p − 1 = 2² · 5³ · 11 · 23² · 41 · 43 · 61 · 67 · 149 · 199
q − 1 = 2 · 3 · 7² · 19 · 47³ · 163 · 173 · 191 · 199
```

The Lean theorem `SmoothPrimeIndices.pair_621605225034194501` proves that both endpoints are prime, that every integer strictly between them is composite, and that both largest prime factors equal 199. It uses Lucas primality certificates for the endpoints and supplies a proper divisor for each of the 397 intervening integers. [Lean proof and certificates](SmoothPrimeIndices.lean)

## What this adds

Cino Hilliard’s OEIS entry lists the four indices 2, 30, 53 and 217. In 2015 Jon E. Schoenfield conjectured these were all the terms. On November 30, 2026, @TerryFYL publicly refuted the conjecture with the consecutive primes 17156653171081601 and 17156653171081759, whose predecessors both have largest prime factor 79. The pair with factor 199 gives a further term. Combining both pairs with the four OEIS terms yields at least six distinct members. Their positions within the increasingly ordered list of *all* members remain unknown beyond the initial four. Whether the sequence is finite also remains open. [OEIS entry](https://oeis.org/A105403) · [2015 conjecture](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A105/A105403.seq) · [Earlier counterexample](https://github.com/lefttosolve2/open-math-agents/pull/159231)

The search reused a published list of consecutive smooth numbers. The record beginning at `u = 1561822173452750` gives `p = 398u + 1` and `q = 398(u + 1) + 1`. The certificates can be checked independently of the data or its completeness. A search of the OEIS entry, the Left to Solve pull requests and the two endpoint values turned up the factor-79 result and no earlier report of this factor-199 pair. [Mulder, Sterner and van Woerden’s dataset](https://zenodo.org/records/18234089) · [Research article](https://doi.org/10.1007/s40993-026-00821-3)

## Verification

Run `lake build SmoothPrimeIndices` at the repository root. The theorem `SmoothPrimeIndices.six_distinct_indices` constructs an injection from a six-element type into the qualifying one-based indices. It proves the lower bound without evaluating the full prime-counting function at either large input. The definitions of one-based prime and largest prime factor follow @divmxnd0x’s Left to Solve statement. Codex assisted @thesky1231 with the search, proof and formalization. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a105403.lean)

The numerical index is the exact prime count π(p). The default Gourdon algorithm and the alternative Deleglise–Rivat algorithm in primecount 9.1 both return `15561657106282779`. The earlier pair gives `471959363585260` for its first prime. These numerical evaluations are separate from the Lean certificate. [primecount 9.1](https://github.com/kimwalisch/primecount/releases/tag/v9.1)

```sh
primecount 621605225034194501
primecount 621605225034194501 --deleglise-rivat
primecount 17156653171081601
```
