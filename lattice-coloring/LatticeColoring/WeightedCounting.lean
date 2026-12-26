import Mathlib

/-! The finite moment inequality used for counting distinct norms.
This section does not assume or establish the analytic estimates. -/

namespace HamiltonBins.Moments

private theorem min_product {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) :
    (a*b)^2 ≤ min a b * (a^3+b^3) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    have t : a*b^2 ≤ a^3 + b^3 := by
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg b), pow_nonneg pa 3]
    exact le_trans (le_of_eq (by ring : (a*b)^2 = a*(a*b^2)))
      (mul_le_mul_of_nonneg_left t pa)
  · rw [min_eq_right h]
    have t : b*a^2 ≤ a^3 + b^3 := by
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg a), pow_nonneg pb 3]
    exact le_trans (le_of_eq (by ring : (a*b)^2 = b*(b*a^2)))
      (mul_le_mul_of_nonneg_left t pb)

/-- U and V are the two test weights at each central norm. A target
norm receives at most W in total when the tests are counted from
one of their target vertices. -/
theorem weighted_target_bound {ι : Type} (S G : Finset ι) (U V W : ι → ℝ)
    (hu : ∀ n ∈ S, 0 ≤ U n) (hv : ∀ n ∈ S, 0 ≤ V n)
    (cover : (∑ n ∈ S, min (U n) (V n)) ≤ ∑ m ∈ G, W m) :
    (∑ n ∈ S, U n * V n)^4 ≤
    G.card * (∑ m ∈ G, (W m)^2) * (∑ n ∈ S, ((U n)^3+(V n)^3))^2 := by
  have pos (n : ι) (hn : n ∈ S) : 0 ≤ min (U n) (V n) :=
    le_min (hu n hn) (hv n hn)
  have first := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r:=fun n => U n * V n) (g:=fun n => (U n)^3+(V n)^3)
    pos (fun n hn => add_nonneg (pow_nonneg (hu n hn) _) (pow_nonneg (hv n hn) _))
    (fun n hn => min_product (hu n hn) (hv n hn))
  have second : (∑ m ∈ G, W m)^2 ≤ (G.card:ℝ) * ∑ m ∈ G, (W m)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) W
  have control := le_trans (pow_le_pow_left₀ (Finset.sum_nonneg pos) cover 2) second
  have sq := pow_le_pow_left₀ (sq_nonneg _) first 2
  rw [← pow_mul, mul_pow (∑ n ∈ S, min (U n) (V n))] at sq
  exact sq.trans (mul_le_mul_of_nonneg_right control (sq_nonneg _))

/-- A finite set of weighted tests can be assigned to target norms.
The sum of test weights at each center dominates the smaller test
mass there, and each assigned target receives at most its stated
capacity. No multiplicity estimate is needed beyond these hypotheses. -/
theorem assigned_target_bound {ι α : Type} [DecidableEq ι]
    (S G : Finset ι) (U V W : ι → ℝ) (tests : Finset α)
    (center target : α → ι) (mass : α → ℝ)
    (hu : ∀ n ∈ S, 0 ≤ U n) (hv : ∀ n ∈ S, 0 ≤ V n)
    (hc : ∀ i ∈ tests, center i ∈ S) (ht : ∀ i ∈ tests, target i ∈ G)
    (hmin : ∀ n ∈ S, min (U n) (V n) ≤ ∑ i ∈ tests with center i = n, mass i)
    (hmax : ∀ n ∈ G, (∑ i ∈ tests with target i = n, mass i) ≤ W n) :
    (∑ n ∈ S, U n * V n)^4 ≤
    G.card * (∑ m ∈ G, (W m)^2) * (∑ n ∈ S, ((U n)^3+(V n)^3))^2 := by
  apply weighted_target_bound S G U V W hu hv
  calc
    _ ≤ ∑ n ∈ S, ∑ i ∈ tests with center i = n, mass i := Finset.sum_le_sum hmin
    _ = ∑ i ∈ tests, mass i := Finset.sum_fiberwise_of_maps_to hc mass
    _ = ∑ n ∈ G, ∑ i ∈ tests with target i = n, mass i :=
      (Finset.sum_fiberwise_of_maps_to ht mass).symm
    _ ≤ _ := Finset.sum_le_sum hmax

end HamiltonBins.Moments

#print axioms HamiltonBins.Moments.weighted_target_bound
#print axioms HamiltonBins.Moments.assigned_target_bound
