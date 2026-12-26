import FibNormSource
import FibTriplePrime
import FibPrimeFamilies

/-!
# Irreducible positive Fibonomial rows in dyadic and prime families

The first import is the unmodified Left to Solve proof by @follperson, with
the reciprocal criterion on the canonical Dickson polynomial. The remaining
imports prove irreducibility of that polynomial under the stated hypotheses.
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

namespace FibRoot.Triples.Gap

theorem lift_positive_row {m : ℕ} (hm : 0 < m) (h : Irreducible (Q m)) :
    Irreducible (fibPoly (2*m)) := by
  apply (FibNorm.irreducible_iff_half m hm).mpr
  have hs : FibRoot.fibonomial = OMA.S_oeis_a010048.fibonomial := rfl
  have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (Q_monic _).1.isPrimitive).mp h
  simpa [Q, row, hs, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, map_dickson]
    using hi

theorem positive_row_high_order {m : ℕ} (hm : 11 < m) (hp : m.Prime)
    (ho : m - 1 ≤ 2 * orderOf (5 : ZMod m)) : Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (prime_irreducible hm hp ho)

theorem positive_row_minus {m r : ℕ} (hm : 11 < m) (hp : m.Prime)
    (hr : m + 1 = 3 * 2^r) : Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (prime_minus hm hp hr)

theorem positive_row_plus {m r : ℕ} (hm : 11 < m) (hp : m.Prime)
    (hr : m = 3 * 2^r + 1) (hd : 3 ∣ orderOf (5 : ZMod m)) :
    Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (prime_plus hm hp hr hd)

#check positive_row_high_order
#check positive_row_minus
#check positive_row_plus
#print axioms positive_row_high_order
#print axioms positive_row_minus
#print axioms positive_row_plus

end FibRoot.Triples.Gap

#check FibRoot.Triples.irreducible_row
#print axioms FibNorm.irreducible_iff_half
#print axioms FibRoot.Triples.irreducible_Q
#print axioms FibRoot.Triples.irreducible_Q_rat
#print axioms FibRoot.Triples.irreducible_row
