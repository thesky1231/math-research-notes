import Mathlib

namespace TreeRipping

def highPadding (n b : ℕ) : ℕ := (2 * n + 2) ^ max 2 (2 * b)

theorem highPadding_gt (n b : ℕ) :
    n * (2 * n) + 2 * n < highPadding n b := by
  have hpow : (2 * n + 2) ^ 2 ≤ highPadding n b := by
    unfold highPadding
    exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hsmall : n * (2 * n) + 2 * n < (2 * n + 2) ^ 2 := by nlinarith
  exact hsmall.trans_le hpow

/-- The bound covers either the top degree N - 1 or the looser upper bound N. -/
theorem highCoefficientPadding {n b q : ℕ} (hn : 0 < n)
    (hq : q ≤ 2 * n + n * (2 * highPadding n b + 2 * n)) :
    let L := n * (2 * highPadding n b + 2 * n)
    let N := 2 * n + L
    let cutoff := L - n * (2 * n)
    q - cutoff ≤ 2 * n ^ 2 + 2 * n ∧ (q - cutoff) ^ b ≤ N := by
  dsimp only
  let U := highPadding n b
  let L := n * (2 * U + 2 * n)
  have hL : n * (2 * n) ≤ L := by
    unfold L
    exact Nat.mul_le_mul_left n (by omega)
  have hdef : q - (L - n * (2 * n)) ≤ 2 * n ^ 2 + 2 * n := by
    change q ≤ 2 * n + L at hq
    have hmul : n * (2 * n) = 2 * n ^ 2 := by ring
    omega
  refine ⟨hdef, ?_⟩
  change (q - (L - n * (2 * n))) ^ b ≤ 2 * n + L
  calc
    (q - (L - n * (2 * n))) ^ b ≤ ((2 * n + 2) ^ 2) ^ b := by
      exact Nat.pow_le_pow_left (hdef.trans (by nlinarith)) b
    _ = (2 * n + 2) ^ (2 * b) := by rw [pow_mul]
    _ ≤ U := by
      unfold U highPadding
      exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    _ ≤ L := by
      unfold L
      exact (show U ≤ 2 * U + 2 * n by omega).trans
        (Nat.le_mul_of_pos_left _ hn)
    _ ≤ 2 * n + L := by omega

end TreeRipping

#print axioms TreeRipping.highPadding_gt
#print axioms TreeRipping.highCoefficientPadding