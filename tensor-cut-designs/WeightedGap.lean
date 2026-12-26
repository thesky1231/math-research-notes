import WeightedShape
import BalancedSpectrum

/-!
# Gaps in the minimum dimension for complete weighted layers

Every nonnegative instance on an odd number L ≥ 5 of points has minimum
dimension 1, L-1 or L. On 2m points, m ≥ 3, a minimum below m+2 is at most 2.
-/

noncomputable section
namespace JohnsonMix.Weighted
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s D m : ℕ} {p : Fin L → E} {F : Finset ℕ}
variable {w : ℕ → ℝ} {z : ℝ}

private theorem stopped {A B : ℕ → ℝ} {l c : ℝ}
    (hF : F.Nonempty) (hc : l ≤ c) (hr : c < 1)
    (best : z = Affine.optimum F A B l 1 hF)
    (hit : ∀ i ∈ F, z ≤ A i + B i*c) :
    ∃ i∈F, B i ≤ 0 ∧ A i + B i*c = z := by
  have mem : z ∈ Affine.ceilings F A B l 1 := by
    rw [best]
    exact min'_mem _ _
  rcases mem_union.mp mem with a|a
  · obtain ⟨i,hi,e⟩ := mem_image.mp a
    have h := hit i hi
    have h₁ : A i + B i*l ≤ z := le_max_left _ _ |>.trans_eq e
    have h₂ : A i + B i*1 ≤ z := le_max_right _ _ |>.trans_eq e
    have nb : B i ≤ 0 := by
      by_contra! bad
      linarith [mul_lt_mul_of_pos_left hr bad]
    exact ⟨i,hi,nb,le_antisymm (by linarith [mul_le_mul_of_nonpos_left hc nb]) h⟩
  · obtain ⟨⟨i,j⟩,hij,e⟩ := mem_image.mp a
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,pi⟩ := mem_filter.mp hi
    obtain ⟨hj,nj⟩ := mem_filter.mp hj
    have nz : B i - B j ≠ 0 := by linarith
    change Affine.meet A B i j = z at e
    unfold Affine.meet at e
    have eq := (div_eq_iff nz).mp e
    refine ⟨j,hj,nj.le,le_antisymm ?_ (hit j hj)⟩
    apply le_of_mul_le_mul_left _ pi
    linarith [mul_le_mul_of_nonpos_left (hit i hi) nj.le]

theorem collinear (h : ∀ s∈F, z ≤ w s * line L s 1) :
    1 ∈ attainable L F w z := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p := fun _ : Fin L => e
  have hp : IsUnitFamily p := by intro i; simp [p,e]
  have g : Shape p 1 := by
    intro i j
    simp [p,show ‖e‖=1 by simp [e]]
  refine ⟨p,hp,?_⟩
  intro S hs
  have row : energy p S = line L S.card 1 := by
    rw [energy,row_of_gram g _ (sign_square S),Fintype.card_fin,sign_sum]
    unfold line delta
    ring
  rw [row]
  exact h _ hs

private theorem interior_of_nonpos (hL : 5 ≤ L) (hs : s ≤ L)
    (nonpos : delta L s ≤ 0) : Interior L s := by
  have hl : (5:ℝ) ≤ L := by exact_mod_cast hL
  unfold delta at nonpos
  have extreme : (0:ℝ) < ((L:ℝ)-1)*((L:ℝ)-4) := by
    exact mul_pos (by linarith) (by linarith)
  by_contra h
  unfold Interior at h
  have cases : s = 0 ∨ s = 1 ∨ s = L-1 ∨ s = L := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · norm_num at nonpos
    nlinarith
  · norm_num at nonpos
    linarith
  · rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one] at nonpos
    linarith
  · nlinarith

/-- Every optimum that cannot be realized at correlation one has a flat
interior layer. The maximizing parameter need not be unique. -/
theorem flat_at_maximum (hL : 5 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    (weights : ∀ i∈F, 0 ≤ w i) (hp : IsUnitFamily p)
    (hit : Meets F w p (weightedValue L F w hF))
    (noOne : 1 ∉ attainable L F w (weightedValue L F w hF)) :
    correlation p < 1 ∧ ∃ s∈F, Interior L s ∧ Flat p s := by
  have two : 2 ≤ L := by omega
  let t := weightedValue L F w hF
  have pos : 0 < t := by
    by_contra! bad
    apply noOne
    apply collinear
    intro i hi
    apply le_trans bad
    apply mul_nonneg (weights i hi)
    unfold line delta
    linarith [sq_nonneg ((L:ℝ)-2*i)]
  have avg := average_bound two valid hp hit
  have hc := correlation_mem two hp
  have less : correlation p < 1 := by
    refine lt_of_le_of_ne hc.2 ?_
    intro eq
    rw [eq] at avg
    exact noOne (collinear avg)
  have h (i : ℕ) (hi : i ∈ F) :
      t ≤ intercept L w i + slope L w i * correlation p := by
    have a := avg i hi
    unfold t intercept slope
    unfold line at a
    linarith
  obtain ⟨i,hi,nonpos,tight⟩ := stopped hF hc.1 less (z:=t) (A:=intercept L w)
      (B:=slope L w) rfl h
  have pi : 0 < w i := by
    refine lt_of_le_of_ne (weights _ hi) ?_
    intro zero
    unfold slope intercept at tight
    rw [← zero] at tight
    linarith
  have inn := interior_of_nonpos hL (valid i hi)
    (nonpos_of_mul_nonpos_right nonpos pi)
  refine ⟨less,i,hi,inn,tight_flat two hp hit hi pi ?_⟩
  unfold slope intercept t at tight
  unfold line
  linarith


/-- In a flat interior layer with unequal sign counts the additive
freedom disappears, including at critical weights. -/
theorem constant_coordinates {b : Fin L → ℝ}
    (hp : IsUnitFamily p) (flat : Flat p s) (inside : Interior L s)
    (unbalanced : 2*s ≠ L) (eq : Matrix.gram ℝ p = Balanced.gram b) :
    ∀ i j, b i = b j := by
  intro i j
  by_cases same : i=j
  · exact congrArg b same
  have ex : (univ \ ({i,j}:Finset (Fin L))).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,card_pair same]
    unfold Interior at inside
    omega
  obtain ⟨k,hk⟩ := ex
  have both := (mem_sdiff.mp hk).2
  simp at both
  have e := off_center hp flat inside same both.1 both.2
  have ne : (L:ℝ)-2*s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast unbalanced.symm)
  have zero := (mul_eq_zero.mp e).resolve_left ne
  rw [inner_sub_right, ← Matrix.gram_apply, ← Matrix.gram_apply, eq] at zero
  simp only [Balanced.gram, Matrix.of_apply, if_neg both.1, if_neg both.2] at zero
  linarith

theorem range_bounds (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    (least : IsLeast (attainable L F w (weightedValue L F w hF)) D) :
    1 ≤ D ∧ D ≤ L := by
  constructor
  · by_contra! bad
    obtain ⟨p,hp,_⟩ := least.1
    have e : D = 0 := by omega
    subst D
    let i : Fin L := ⟨0,by omega⟩
    have h := hp i
    rw [Subsingleton.elim (p i) 0,norm_zero] at h
    norm_num at h
  · apply least.2
    obtain ⟨c,hc,ok⟩ :=
      (guarantee_iff hL valid w _).mp (weighted_maximum hL valid hF w).1
    obtain ⟨p,hp,eq⟩ := constant_levels hL hc
    refine ⟨p,hp,?_⟩
    intro S hs
    rw [eq]
    exact ok _ hs

/-- Weighted complete layers on an odd number of points. -/
theorem odd_gap (hL : 3 ≤ L) (odd : Odd L)
    (valid : Valid L F) (hF : F.Nonempty) (weights : ∀ i∈F, 0 ≤ w i)
    (least : IsLeast (attainable L F w (weightedValue L F w hF)) D) :
    D = 1 ∨ D = L-1 ∨ D = L := by
  obtain ⟨pos,upper⟩ := range_bounds (by omega) valid hF least
  obtain ⟨m,hm⟩ := odd
  by_cases large : 5 ≤ L
  · by_cases one : 1 ∈ attainable L F w (weightedValue L F w hF)
    · have le := least.2 one
      omega
    obtain ⟨p,hp,hit⟩ := least.1
    obtain ⟨less,s,_,inside,flat⟩ := flat_at_maximum large valid hF weights hp hit one
    obtain ⟨b,eq,sm⟩ := flat_gram hp flat inside
    have same := constant_coordinates hp flat inside (by omega) eq
    have good : ∀ i, b i ≠ 0 := by
      intro i hi
      have z (j) : b j = 0 := (same j i).trans hi
      simp only [z, sum_const_zero] at sm
      have lpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      exact (mul_pos lpos (sub_pos.mpr less)).ne sm
    have low := Balanced.rank_lower (b:=b) (by omega)
      (fun i _ h _ => (good i h).elim)
    rw [← eq] at low
    have cons := low.trans (gram_rank p)
    omega
  · omega

/-- Weighted complete layers on 2m points. -/
theorem even_gap (large : 3 ≤ m)
    (valid : Valid (2*m) F) (hF : F.Nonempty) (weights : ∀ i∈F, 0 ≤ w i)
    (least : IsLeast (attainable (2*m) F w (weightedValue (2*m) F w hF)) D) :
    D = 1 ∨ D = 2 ∨ (m+2 ≤ D ∧ D ≤ 2*m) := by
  obtain ⟨pos,upper⟩ := range_bounds (by omega) valid hF least
  by_cases high : m+2 ≤ D
  · exact Or.inr (Or.inr ⟨high,upper⟩)
  by_cases one : 1 ∈ attainable (2*m) F w (weightedValue (2*m) F w hF)
  · have le := least.2 one
    omega
  obtain ⟨p,hp,hit⟩ := least.1
  obtain ⟨_,s,_,inside,flat⟩ := flat_at_maximum (by omega) valid hF weights hp hit one
  obtain ⟨b,eq,_⟩ := flat_gram hp flat inside
  have ps : (Balanced.gram b).PosSemidef := eq ▸ Matrix.posSemidef_gram ℝ p
  have feas : Balanced.Passes F w (weightedValue (2*m) F w hF) b := by
    intro S hs
    have h := hit S hs
    rw [score eq] at h
    exact h
  have small : (Balanced.gram b).rank ≤ m+1 := by
    rw [←eq]
    exact (gram_rank p).trans (by omega)
  obtain ⟨c,_,qc,passed,rc⟩ := Balanced.rank_gap large weights ps feas small
  obtain ⟨q,g⟩ := realize qc
  have le : D ≤ (Balanced.gram c).rank := by
    apply least.2
    refine ⟨q,units g,?_⟩
    intro S hs
    rw [score g]
    exact passed S hs
  omega

end JohnsonMix.Weighted
end

#print axioms JohnsonMix.Weighted.odd_gap
#print axioms JohnsonMix.Weighted.even_gap
