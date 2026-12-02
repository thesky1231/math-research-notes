import Mathlib

namespace DominatingPair

noncomputable def marginal (y : ℝ) : ℝ :=
  if y ≤ 1 / 2 then y else min 1 (y / 2 + 1 / 4)

theorem marginal_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ marginal y := by
  unfold marginal
  split_ifs
  · exact hy
  · apply le_min <;> linarith

theorem marginal_le_one (y : ℝ) : marginal y ≤ 1 := by
  unfold marginal
  split_ifs with h
  · linarith
  · exact min_le_left _ _

theorem cost_le {y : ℝ} :
    2 * marginal y + max 0 (2 * marginal y - 1) ≤ 2 * y := by
  unfold marginal
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    linarith
  · by_cases h' : y / 2 + 1 / 4 ≤ 1
    · rw [min_eq_right h', max_eq_right (by linarith)]
      linarith
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      linarith

theorem miss_le (y : ℝ) : 1 - marginal y ≤ Real.exp (-y) := by
  unfold marginal
  split_ifs with h
  · have hh := Real.add_one_le_exp (-y)
    linarith
  · by_cases h' : y / 2 + 1 / 4 ≤ 1
    · rw [min_eq_right h']
      have ha : (1:ℝ) / 2 ≤ Real.exp (-(1/2 : ℝ)) := by
        have hh := Real.add_one_le_exp (-(1/2 : ℝ))
        linarith
      have hb : 1 - (y - 1/2) ≤ Real.exp (-(y - 1/2)) := by
        have hh := Real.add_one_le_exp (-(y - 1/2))
        linarith
      calc 1 - (y / 2 + 1 / 4) = (1/2) * (1 - (y - 1/2)) := by ring
        _ ≤ (1/2) * Real.exp (-(y - 1/2)) := by gcongr
        _ ≤ Real.exp (-(1/2 : ℝ)) * Real.exp (-(y - 1/2)) := by gcongr
        _ = Real.exp (-y) := by rw [← Real.exp_add]; congr 1; ring
    · rw [min_eq_left (by linarith), sub_self]
      exact (Real.exp_pos _).le

open Finset

theorem miss_neighborhood {V : Type*} (s : Finset V) (x : V → ℝ)
    (alpha : ℝ) (ha : 0 ≤ alpha)
    (hcover : 1 ≤ ∑ v ∈ s, x v) :
    ∏ v ∈ s, (1 - marginal (alpha * x v)) ≤ Real.exp (-alpha) := by
  calc
    ∏ v ∈ s, (1 - marginal (alpha * x v)) ≤
        ∏ v ∈ s, Real.exp (-(alpha * x v)) := by
      apply prod_le_prod
      · exact fun v _ => sub_nonneg.mpr (marginal_le_one (alpha * x v))
      · exact fun v _ => miss_le (alpha * x v)
    _ = Real.exp (-(alpha * ∑ v ∈ s, x v)) := by
      rw [← Real.exp_sum, mul_sum, sum_neg_distrib]
    _ ≤ Real.exp (-alpha) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hcover ha]


theorem repaired_cost_le {n D L opt alpha cost : ℝ} (hD : 0 < D)
    (hL : n ≤ D * L) (hn : 0 ≤ n) (hopt : 2 * L ≤ opt) (ha : 0 ≤ alpha)
    (halog : Real.log (2 * D) ≤ alpha)
    (hc : cost ≤ 2 * alpha * L + 4 * n * Real.exp (-alpha)) :
    cost ≤ (alpha + 1) * opt := by
  have hx : Real.exp (-alpha) ≤ 1 / (2 * D) := by
    calc
      Real.exp (-alpha) ≤ Real.exp (-Real.log (2 * D)) := by
        exact Real.exp_le_exp.mpr (neg_le_neg halog)
      _ = 1 / (2 * D) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have h2 : 4 * n * (1 / (2 * D)) ≤ 2 * L := by
    have hi : 4 * n * (1 / (2 * D)) = (2 * n) / D := by
      field_simp
      ring
    rw [hi, div_le_iff₀ hD]
    linarith only [hL]
  have he : 4 * n * Real.exp (-alpha) ≤ 2 * L :=
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans h2
  calc
    cost ≤ 2 * alpha * L + 4 * n * Real.exp (-alpha) := hc
    _ ≤ (alpha + 1) * (2 * L) := by linarith only [he]
    _ ≤ (alpha + 1) * opt := mul_le_mul_of_nonneg_left hopt (by positivity)
end DominatingPair
#print axioms DominatingPair.cost_le
#print axioms DominatingPair.miss_neighborhood
#print axioms DominatingPair.repaired_cost_le
