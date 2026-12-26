import LatticeColoring.DyadicBins

/-! The same stratification cannot extend to a pure fourth layer. -/

namespace HamiltonBins
open OMA.S_oeis_a382518 LatticeBins

private theorem early_multiples : (List.range 161).all (fun n =>
    decide (8 ∣ n → 3 ≤ lookup n → n=80 ∨ n=160)) = true := by decide +kernel

private theorem early_residual {f : ℕ → ℕ} (g : greedy f) {n : ℕ}
    (pn : 0 < n) (bn : n ≤ 160) (high : 6 ≤ f n) : n=80 ∨ n=160 := by
  have h := of_decide_eq_true (List.all_eq_true.mp early_multiples n
    (List.mem_range.mpr (by omega)))
  have v := greedy_value_of_certificate g pn (by omega)
  exact h ((bin_six_or_above g pn).mp high).2 (by omega)

/-- The first two lengths in bin 6 are 80 and 160. Their exact 2-adic
orders differ, so this bin cannot have a single prescribed order. -/
theorem first_two_in_six {f : ℕ → ℕ} (g : greedy f) {n : ℕ}
    (pn : 0 < n) (bn : n ≤ 160) : f n=6 ↔ n=80 ∨ n=160 := by
  constructor
  · intro h
    exact early_residual g pn bn (by omega)
  · intro cases
    have v := greedy_value_of_certificate g pn (by omega)
    have hi : 6 ≤ f n := by
      apply (bin_six_or_above g pn).mpr
      have a : lookup 80 = 4 := by decide +kernel
      have b : lookup 160 = 4 := by decide +kernel
      rcases cases with rfl|rfl <;> omega
    have l : latticeLength n := by
      by_contra no
      have := (g n pn).2 no
      omega
    have adm : admissible f n 6 := by
      refine ⟨by decide, ?_⟩
      rintro ⟨a,b,pa,ab,lt,fa,fb,_⟩
      have p := early_residual g pa (by omega) (by omega)
      have q := early_residual g (n:=b) (by omega) (by omega) (by omega)
      omega
    exact le_antisymm (((g n pn).1 l).2 adm) hi

theorem mixed_orders_in_six {f : ℕ → ℕ} (g : greedy f) :
    f 80 = 6 ∧ f 160 = 6 ∧ 16 ∣ 80 ∧ ¬ 32 ∣ 80 ∧ 32 ∣ 160 ∧ ¬ 64 ∣ 160 :=
  ⟨(first_two_in_six g (by decide) (by decide)).mpr (Or.inl rfl),
   (first_two_in_six g (by decide) (by decide)).mpr (Or.inr rfl), by decide⟩

end HamiltonBins

#print axioms HamiltonBins.first_two_in_six
