import FibRowTheorem
import FibIndexTransfer
import FibScaledCheck
import FibPrimeCofactors

/-!
# Positive Fibonomial rows certified by two residue characteristics

The lift to the original rational row uses the reciprocal argument of
@follperson via FibRowTheorem. The definition is due to @sntntHb.
Credit for the new criteria to @thesky1231 with OpenAI Codex.
-/

namespace FibRoot.Triples.Gap

open OMA.S_oeis_a010048

variable {m r b a p c h I : ℕ}

theorem positive_row_six_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=6*b)
    (hb : b.Prime) (hodd : Odd b) (ho : 2*orderOf (4 : ZMod b)=b-1) :
    Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (prime_six_minus hm hp hr hb hodd ho)

theorem positive_row_802 : Irreducible (fibPoly 802) := by
  rw [show 802=2*401 by decide]
  exact lift_positive_row (m:=401) (by decide : 0 < 401) example_401

theorem positive_row_binary_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (hb : Odd b) (h11 : m ≠ 11) (h71 : m ≠ 71)
    (ht : ∀ p : ℕ, p.Prime → p ∣ b → h ∣ orderOf (2 : ZMod p))
    (hI : b-1=h*I) (ho : (3*2^r+3)*I < orderOf (5 : ZMod m)) :
    Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (binary_minus hm hp hr hb h11 h71 ht hI ho)

theorem positive_row_binary_plus (hm : 10 < m) (hp : m.Prime) (hr : m=3*2^r*b+1)
    (hb : Odd b) (ht : ∀ p : ℕ, p.Prime → p ∣ b → h ∣ orderOf (2 : ZMod p))
    (hI : b-1=h*I) (ho : (3*2^r+3)*I < orderOf (5 : ZMod m))
    (hnc : ¬ orderOf (5 : ZMod m) ∣ 2^r*b) : Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (binary_plus hm hp hr hb ht hI ho hnc)

theorem positive_row_scaled_minus_43 (hm : 10 < m) (hp : m.Prime)
    (hr : m+1=3*2^r*b) (hb : Odd b) (hsize : b ≤ 43)
    (h11 : m ≠ 11) (h71 : m ≠ 71) : Irreducible (fibPoly (2*m)) :=
  lift_positive_row hp.pos (scaled_minus_43 hm hp hr hb hsize h11 h71)

theorem positive_row_cofactor (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (ht : 3*b*(a+2) < orderOf (5 : ZMod p)) (hcop : b.Coprime (2*c))
    (hres : p%3=2) : Irreducible (fibPoly (2*m)) :=
  lift_positive_row (hm ▸ Nat.mul_pos ha hp.pos)
    (cofactor_criterion hp hp' ha hm hr ht hcop hres)

theorem positive_row_cofactor_tail (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (hs : 8*b*(a+2) ≤ r) (hcop : b.Coprime (2*c)) (hres : p%3=2) :
    Irreducible (fibPoly (2*m)) :=
  lift_positive_row (hm ▸ Nat.mul_pos ha hp.pos)
    (cofactor_tail hp hp' ha hm hr hs hcop hres)

#check positive_row_six_minus
#check positive_row_802
#print axioms positive_row_six_minus
#print axioms positive_row_802
#print axioms positive_row_binary_minus
#print axioms positive_row_binary_plus
#print axioms positive_row_scaled_minus_43
#print axioms positive_row_cofactor
#print axioms positive_row_cofactor_tail

end FibRoot.Triples.Gap
