import FrontierDecision

namespace McKay

private theorem rectangle_le_quarter_square (a b : ℕ) : a * b ≤ (a+b)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  calc
    a * b * 4 = 4 * a * b := by ring
    _ ≤ (a + b)^2 := four_mul_le_sq_add a b

/-- Cardinality of the key space of a compressed frontier layer. -/
theorem frontier_card (k r : ℕ) : Fintype.card (Cut k r) = 2^(k*r) := by
  simp [Cut, pow_mul, mul_comm k r]

theorem frontier_bound (k r : ℕ) :
    Fintype.card (Cut k r) ≤ 2^((k+r)^2/4) := by
  rw [frontier_card]
  exact Nat.pow_le_pow_right (by decide) (rectangle_le_quarter_square k r)

/-- Each step chooses one root bit and a row of r outgoing bits. -/
theorem transition_card (k r : ℕ) :
    Fintype.card (Cut k (r+1) × Bool × (Fin r → Bool)) = 2^((k+1)*(r+1)) := by
  rw [Fintype.card_prod, frontier_card, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin, Fintype.card_bool]
  rw [Nat.add_mul, one_mul, pow_add, pow_succ]
  ring

theorem transition_bound (k r : ℕ) :
    Fintype.card (Cut k (r+1) × Bool × (Fin r → Bool)) ≤ 2^((k+r+2)^2/4) := by
  rw [transition_card]
  apply Nat.pow_le_pow_right (by decide)
  convert rectangle_le_quarter_square (k+1) (r+1) using 3
  omega

end McKay
#print axioms McKay.frontier_bound
#print axioms McKay.transition_bound
