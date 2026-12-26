import TwoSidedWindow
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper bounds for weighted sums in the two CRT windows

This file proves the combinatorial inequality behind the two histograms
in Section 7 of the signed-square cutoff note for OEIS A390380.
The possible powers can be any finite set of coprime odd moduli with roots.
No analytic input or computed prime counts are assumed here.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace SignedSquares

open Finset

/-- Absolute value of the representative closest to zero. -/
def centeredAbs (p z : ℤ) : ℤ := min (z % p) (p - z % p)

variable {n s p q a u S U : ℤ}

private lemma center_properties (hp : 0 < p) (ho : p % 2 = 1) (z : ℤ) :
    0 ≤ centeredAbs p z ∧ 2 * centeredAbs p z < p ∧
      (p ∣ centeredAbs p z - z ∨ p ∣ centeredAbs p z + z) := by
  have hl := Int.emod_nonneg z hp.ne'
  have hh := Int.emod_lt_of_pos z hp
  unfold centeredAbs
  refine ⟨by omega, by omega, ?_⟩
  have he := Int.emod_add_mul_ediv z p
  by_cases h : z % p ≤ p - z % p
  · left
    rw [min_eq_left h]
    exact ⟨-(z / p), by linarith⟩
  right
  rw [min_eq_right (by omega)]
  exact ⟨1 + z / p, by linarith⟩

private lemma centered_eq {z : ℤ} (ha : 0 < a) (ha' : 2 * a < p)
    (hd : p ∣ z - a ∨ p ∣ z + a) : centeredAbs p z = a := by
  unfold centeredAbs
  rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show z = a + p * k by linarith, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt ha.le (by omega : a < p)]
    omega
  rw [show z = p - a + p * (k - 1) by linarith, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega : 0 ≤ p - a) (by omega : p - a < p)]
  omega

private lemma component {q : ℤ} (hp : 0 < p) (ho : p % 2 = 1)
    (hc : IsCoprime p q) (ha : 0 < a) (ha' : 2 * a < p)
    (hroot : p ∣ n - a ^ 2) :
    ∃ u : ℤ, 0 < u ∧ 2 * u < p ∧ p ∣ n - (q * u) ^ 2 ∧
      centeredAbs p (centeredAbs p q * u) = a := by
  obtain ⟨c, d, hcd⟩ := hc
  let u := centeredAbs p (d * a)
  obtain ⟨hl, hh, hd⟩ := center_properties hp ho (d * a)
  have huv : p ∣ q * u - a ∨ p ∣ q * u + a := by
    rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨q * k - a * c, ?_⟩
      unfold u
      linear_combination q * hk + a * hcd
    right
    refine ⟨q * k + a * c, ?_⟩
    unfold u
    linear_combination q * hk - a * hcd
  have hm : p ∣ n - (q * u) ^ 2 := by
    rw [show n - (q * u) ^ 2 = (n - a ^ 2) - (q * u - a) * (q * u + a) by ring]
    apply dvd_sub hroot
    exact huv.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have key : centeredAbs p (centeredAbs p q * u) = a := by
    apply centered_eq ha ha'
    obtain ⟨_, _, hq⟩ := center_properties hp ho q
    rcases hq with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases huv with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      exact ⟨k * u + j, by linear_combination u * hk + hj⟩
    · right
      exact ⟨k * u + j, by linear_combination u * hk + hj⟩
    · right
      exact ⟨k * u - j, by linear_combination u * hk - hj⟩
    · left
      exact ⟨k * u - j, by linear_combination u * hk - hj⟩
  refine ⟨u, ?_, hh, hm, key⟩
  change 0 ≤ u at hl
  by_contra! h
  rw [show u = 0 by omega, mul_zero] at key
  simp [centeredAbs] at key
  omega

/-- At residue r, the suffix beginning at index j counts all weights
whose cutoff reaches j. Indices never exceed the histogram capacity. -/
def suffix (tested : Finset ℤ) (w : ℤ → ℕ) (p r j : ℤ) (cutoff : ℤ → ℤ) : ℕ :=
  ∑ q ∈ tested, if centeredAbs p q = r ∧ j ≤ cutoff q then w q else 0

/-- Score at a fixed candidate a, as a sum over residue rows.
In the upper histogram the two destinations coincide at most once.
The disjunction counts such a destination only once. -/
def rootScore (S U p a : ℤ) (tested : Finset ℤ) (w : ℤ → ℕ) : ℕ :=
  let m := (p - 1) / 2
  ∑ r ∈ Icc 1 m,
    ((∑ j ∈ Icc 1 m,
      if centeredAbs p (r * j) = a then
        suffix tested w p r j (fun q => U / q - p)
      else 0) +
    (∑ j ∈ Icc 1 ((m + 1) / 2),
      if centeredAbs p (r * j) = a ∨ centeredAbs p (r * (m + 1 - j)) = a then
        suffix tested w p r j (fun q => p - (S + q - 1) / q)
      else 0))

/-- The maximum score is taken over all nonzero centered absolute values. -/
def maxScore (S U p : ℤ) (tested : Finset ℤ) (w : ℤ → ℕ) : ℕ :=
  (Icc 1 ((p - 1) / 2)).sup (fun a => rootScore S U p a tested w)

private def contribution (S U p a : ℤ) (w : ℤ → ℕ) (q r : ℤ) : ℕ :=
  let m := (p - 1) / 2
  (∑ j ∈ Icc 1 m,
    if centeredAbs p (r * j) = a then
      if centeredAbs p q = r ∧ j ≤ U / q - p then w q else 0
    else 0) +
  (∑ j ∈ Icc 1 ((m + 1) / 2),
    if centeredAbs p (r * j) = a ∨ centeredAbs p (r * (m + 1 - j)) = a then
      if centeredAbs p q = r ∧ j ≤ p - (S + q - 1) / q then w q else 0
    else 0)

private lemma regroup (S U p a : ℤ) (tested : Finset ℤ) (w : ℤ → ℕ) :
    (∑ q ∈ tested, ∑ r ∈ Icc 1 ((p - 1) / 2), contribution S U p a w q r) =
      rootScore S U p a tested w := by
  rw [sum_comm]
  unfold rootScore
  apply sum_congr rfl
  intro r _
  unfold contribution
  simp only [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : centeredAbs p (r * j) = a <;> simp [h, suffix]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    let m := (p - 1) / 2
    by_cases h : centeredAbs p (r * j) = a ∨ centeredAbs p (r * (m + 1 - j)) = a
    · unfold m at h
      simp only [if_pos h, suffix]
    · unfold m at h
      simp only [if_neg h, sum_const_zero]

private lemma covers_one (w : ℤ → ℕ) (hp : 0 < p) (ho : p % 2 = 1)
    (ha : 0 < a) (hu : 0 < u) (hu' : 2 * u < p)
    (key : centeredAbs p (centeredAbs p q * u) = a)
    (bounds : u ≤ U / q - p ∨ min u ((p + 1) / 2 - u) ≤ p - (S + q - 1) / q) :
    w q ≤ ∑ r ∈ Icc 1 ((p - 1) / 2), contribution S U p a w q r := by
  let r := centeredAbs p q
  let m := (p - 1) / 2
  have hr : r ∈ Icc 1 m := by
    obtain ⟨hl, hh, _⟩ := center_properties hp ho q
    have hne : centeredAbs p q ≠ 0 := by
      intro h
      rw [h, zero_mul] at key
      simp [centeredAbs] at key
      omega
    rw [mem_Icc]
    unfold r m
    omega
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  unfold contribution
  rcases bounds with hl | hh
  · have hi : u ∈ Icc 1 m := by rw [mem_Icc]; unfold m; omega
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    rw [if_pos key, if_pos ⟨rfl, hl⟩]
  let j := min u (m + 1 - u)
  have hj : j ∈ Icc 1 ((m + 1) / 2) := by
    rw [mem_Icc]
    unfold j m
    omega
  have hj' : j ≤ p - (S + q - 1) / q := by unfold j m; omega
  have hit : centeredAbs p (r * j) = a ∨ centeredAbs p (r * (m + 1 - j)) = a := by
    rcases (show j = u ∨ m + 1 - j = u by unfold j; omega) with h | h
    · left
      rw [h]
      exact key
    right
    rw [h]
    exact key
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hj)
  rw [if_pos hit, if_pos ⟨rfl, hj'⟩]

/-- The finite combinatorial bound of Section 7. The actual set can be
any subset of the tested moduli, provided each actual modulus is odd,
coprime to p, in the product window, and admits a root of n.
No test on the extra elements of the larger set is needed. -/
theorem Exception.weighted_histogram_bound (e : Exception n s)
    (hp : 3 ≤ p) (hop : p % 2 = 1) (hn : ¬ p ∣ n)
    (ha : ∃ b : ℤ, p ∣ n - b ^ 2)
    (hS : S ≤ s) (hU : s < U)
    (actual tested : Finset ℤ) (w : ℤ → ℕ)
    (sub : actual ⊆ tested)
    (ok : ∀ q ∈ actual, 0 < q ∧ q % 2 = 1 ∧ IsCoprime p q ∧
      U ≤ 2 * (p * q) ∧ p * q < 2 * S ∧ ∃ b : ℤ, q ∣ n - b ^ 2) :
    ∑ q ∈ actual, w q ≤ maxScore S U p tested w := by
  have hp' : 0 < p := by omega
  obtain ⟨b, hb⟩ := ha
  let a := centeredAbs p b
  obtain ⟨hl, hh, hmod⟩ := center_properties hp' hop b
  have hroot : p ∣ n - a ^ 2 := by
    rw [show n - a ^ 2 = (n - b ^ 2) - (a - b) * (a + b) by ring]
    apply dvd_sub hb
    exact hmod.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have hpos : 0 < a := by
    change 0 ≤ a at hl
    by_contra! h
    rw [show a = 0 by omega] at hroot
    exact hn (by simpa using hroot)
  change 2 * a < p at hh
  have ha : a ∈ Icc 1 ((p - 1) / 2) := by rw [mem_Icc]; omega
  unfold maxScore
  apply Finset.le_sup_of_le ha
  rw [← regroup]
  apply le_trans _ (Finset.sum_le_sum_of_subset sub)
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hq', hoq, hc, lo, hi, hqroot⟩ := ok q hq
  obtain ⟨u, hu, hu', huq, key⟩ := component hp' hop hc hpos hh hroot
  exact covers_one w hp' hop hpos hu hu' key
    (e.histogram_cutoff hp hq' hop hoq hc hu hu' huq hqroot hS hU lo hi)

end SignedSquares
