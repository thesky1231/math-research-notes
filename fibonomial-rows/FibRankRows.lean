import FibRankExamples
import OMAStatements.S_oeis_a010048

/-!
# Two-prime criteria in the original A010048 statement

The original row definition is by @sntntHb.  The standalone recheck
script uses the unchanged two definitions at the pinned upstream commit.
No reciprocal criterion or unresolved conjecture is used here.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Rank

open Polynomial OMA.S_oeis_a010048

variable {p h r t : ℕ}

lemma original_row (n : ℕ) :
    (positiveRow n).map (Int.castRingHom ℚ) = fibPoly n := by
  have h : FibRoot.fibonomial = OMA.S_oeis_a010048.fibonomial := rfl
  simp [positiveRow, row, h, fibPoly, Polynomial.map_sum, Polynomial.map_mul]

theorem positive_row_two_primes [Fact p.Prime] (hp₅ : p≠5)
    (ho : Odd h) (hd : h ∣ p+1)
    (hz : p ∣ Nat.fib h)
    (hr : ∀ j : ℕ, 0 < j → j < h → ¬p ∣ Nat.fib j)
    (ht : Odd t) (hp : p=4*2^r*t+1)
    (test : TorusTest p h (2^r)) :
    Irreducible (fibPoly (2*(h*2^r))) := by
  rw [← original_row]
  exact two_prime_criterion hp₅ ho hd hz hr ht hp test

theorem positive_row_prime_pair [Fact p.Prime] (hh : h.Prime) (hph : p+1=2*h)
    (h₅ : ¬IsSquare (5 : ZMod p)) (ht : Odd t) (hp : p=4*2^r*t+1) :
    Irreducible (fibPoly (2*(h*2^r))) := by
  rw [← original_row]
  exact prime_pair hh hph h₅ ht hp

theorem row_54 : Irreducible (fibPoly 54) := by
  rw [← original_row]
  exact example_54

theorem row_40895488 : Irreducible (fibPoly 40895488) := by
  rw [← original_row]
  exact example_40895488

#check row_54
#check row_40895488
#print axioms row_54
#print axioms row_40895488
#check positive_row_two_primes
#check positive_row_prime_pair
#print axioms original_row
#print axioms positive_row_two_primes
#print axioms positive_row_prime_pair

end FibRoot.Rank
