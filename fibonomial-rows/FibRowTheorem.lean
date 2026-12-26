import FibNormSource
import FibTriplePrime

/-!
# Irreducibility of the positive Fibonomial rows of degree 6 · 2^r

The first import is the unmodified Left to Solve proof by @follperson, with
the reciprocal criterion on the canonical Dickson polynomial. The second
import proves the irreducibility of that polynomial for this family.
The final statement uses the original row definition by @sntntHb.
Credit for the family result: @thesky1231 with OpenAI Codex assistance.
-/

open Polynomial OMA.S_oeis_a010048

theorem FibRoot.Triples.irreducible_row (r : ℕ) :
    Irreducible (fibPoly (6 * 2^r)) := by
  rw [show 6 * 2^r = 2 * (3 * 2^r) by ring]
  apply (FibNorm.irreducible_iff_half _ (by positivity)).mpr
  have hs : FibRoot.fibonomial = OMA.S_oeis_a010048.fibonomial := rfl
  simpa [FibRoot.Q, FibRoot.row, hs,
    Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, map_dickson]
      using FibRoot.Triples.irreducible_Q_rat r

#check FibRoot.Triples.irreducible_row
#print axioms FibNorm.irreducible_iff_half
#print axioms FibRoot.Triples.irreducible_Q
#print axioms FibRoot.Triples.irreducible_Q_rat
#print axioms FibRoot.Triples.irreducible_row
