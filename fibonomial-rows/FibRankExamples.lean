import FibRankPair
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.Prime

/-!
# Two concrete instances of the odd-rank criterion

Degree 54 has odd half-degree 27, so the prime-pair corollary does
not apply.  Its polynomial coprimality check uses an explicit
Bezout identity.  Degree 40,895,488 uses the automatic criterion
and has half-degree divisible by 512.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Rank

open Polynomial

private lemma coprime27 :
    IsCoprime ((X : (ZMod 53)[X])^4+1) ((X-1)^18-(X+1)^18) := by
  have hc : (53 : (ZMod 53)[X]) = 0 := by
    rw [← map_ofNat C 53,show (53 : ZMod 53)=0 by decide,C_0]
  refine ⟨1 + 19*X^4 - 12*X^6 + 14*X^8 + 21*X^10 + 13*X^12 - 12*X^14 + 20*X^16,
      30*X^3,?_⟩
  linear_combination -(20*X^4+924*X^6+9699*X^8+36027*X^10+55041*X^12+
    36027*X^14+9699*X^16+924*X^18+20*X^20)*hc

lemma test27 : TorusTest 53 27 1 := by
  intro l hl hd
  change l ∣ 3^3 at hd
  have hh : l=3 := ((Nat.dvd_prime Nat.prime_three).mp
    (hl.dvd_of_dvd_pow hd)).resolve_left hl.ne_one
  rw [hh]
  exact coprime27

theorem example_54 :
    Irreducible ((positiveRow 54).map (Int.castRingHom ℚ)) := by
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  refine two_prime_criterion (p:=53) (h:=27) (r:=0) (t:=13)
    (by decide) (by decide) (by decide) (by norm_num) ?_ (by decide) (by decide) test27
  intro j hj hj'
  have he : ∀ i : Fin 27, 0 < i.val → ¬53 ∣ Nat.fastFib i.val := by decide
  simpa only [Nat.fastFib_eq] using he ⟨j,hj'⟩ hj

theorem example_40895488 :
    Irreducible ((positiveRow 40895488).map (Int.castRingHom ℚ)) := by
  let : Fact (Nat.Prime 79873) := ⟨by norm_num⟩
  refine prime_pair (p:=79873) (h:=39937) (r:=9) (t:=39)
    (by norm_num) (by decide) ?_ (by decide) (by decide)
  rw [ZMod.euler_criterion 79873 (by decide : (5 : ZMod 79873) ≠ 0)]
  change (5 : ZMod 79873)^39936 ≠ 1
  rw [show 39936=3*13*2*2*2*2*2*2*2*2*2*2 by decide]
  rw [pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul]
  rw [show (5 : ZMod 79873)^3 = 125 by decide]
  rw [show (125 : ZMod 79873)^13 = 1807 by decide]
  rw [show (1807 : ZMod 79873)^2 = 70329 by decide]
  rw [show (70329 : ZMod 79873)^2 = 32716 by decide]
  rw [show (32716 : ZMod 79873)^2 = 38456 by decide]
  rw [show (38456 : ZMod 79873)^2 = 15341 by decide]
  rw [show (15341 : ZMod 79873)^2 = 40423 by decide]
  rw [show (40423 : ZMod 79873)^2 = 56968 by decide]
  rw [show (56968 : ZMod 79873)^2 = 33161 by decide]
  rw [show (33161 : ZMod 79873)^2 = 40330 by decide]
  rw [show (40330 : ZMod 79873)^2 = 55001 by decide]
  rw [show (55001 : ZMod 79873)^2 = 79872 by decide]
  decide

end FibRoot.Rank
