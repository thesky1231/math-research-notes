import JohnsonRigidity
import BalancedGram

/-!
# Weighted complete layers and their Gram matrices

We bridge the optimizer in Euclidean space and the additive Gram family.
The dimension in the realization theorem is the exact real matrix rank.
-/

noncomputable section
namespace JohnsonMix.Weighted
open Finset
open scoped Matrix RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s D : ℕ} {p : Fin L → E} {F : Finset ℕ}
variable {b : Fin L → ℝ} {w : ℕ → ℝ} {z : ℝ}

/-- Dimensions in which all the weighted inequalities at a given level hold. -/
def attainable (L : ℕ) (F : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) : Set ℕ :=
  {D | ∃ p : Fin L → EuclideanSpace ℝ (Fin D), IsUnitFamily p ∧ Meets F w p z}

theorem gram_rank (p : Fin L → EuclideanSpace ℝ (Fin D)) :
    (Matrix.gram ℝ p).rank ≤ D := by
  let A : Matrix (Fin D) (Fin L) ℝ := Matrix.of (fun i j => p j i)
  have eq : Matrix.gram ℝ p = Aᵀ * A := by
    ext i j
    rw [Matrix.gram_apply,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,A,Matrix.of_apply,
      star_trivial,dotProduct,mul_comm]
  rw [eq, Matrix.rank_transpose_mul_self]
  simpa using A.rank_le_card_height

/-- A real PSD matrix is realized in Euclidean space of its own rank. -/
theorem realize_matrix {G : Matrix (Fin L) (Fin L) ℝ} (ps : G.PosSemidef) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin G.rank), Matrix.gram ℝ p = G := by
  obtain ⟨m,v,h⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ps
  let A : Matrix (Fin m) (Fin L) ℝ := Matrix.of v
  have eq : G = Aᵀ * A := by
    ext i j
    rw [h, Matrix.sum_apply, Matrix.mul_apply]
    simp [Matrix.vecMulVec_apply,A]
  let U := Submodule.span ℝ (Set.range A.col)
  let f := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let V := U.map f.toLinearMap
  let e : U ≃ₗ[ℝ] V := Submodule.equivMapOfInjective f.toLinearMap f.injective U
  have fr : G.rank = Module.finrank ℝ V := by
    rw [eq, Matrix.rank_transpose_mul_self, Matrix.rank_eq_finrank_span_cols]
    exact e.finrank_eq
  let q : Fin L → V := fun i => ⟨f (A.col i),
    Submodule.mem_map.mpr ⟨A.col i, Submodule.subset_span (Set.mem_range_self i), rfl⟩⟩
  rw [fr]
  refine ⟨fun i => (stdOrthonormalBasis ℝ V).repr (q i), ?_⟩
  ext i j
  rw [Matrix.gram_apply, LinearIsometryEquiv.inner_map_map]
  change ⟪WithLp.toLp 2 (A.col i), WithLp.toLp 2 (A.col j)⟫ = G i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, eq]
  simp [Matrix.mul_apply, dotProduct, Matrix.col, mul_comm]

theorem realize (ps : (Balanced.gram b).PosSemidef) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin (Balanced.gram b).rank),
        Matrix.gram ℝ p = Balanced.gram b := realize_matrix ps

theorem units (eq : Matrix.gram ℝ p = Balanced.gram b) : IsUnitFamily p := by
  intro i
  have t := congrArg (fun M : Matrix (Fin L) (Fin L) ℝ => M i i) eq
  simp only [Matrix.gram_apply,real_inner_self_eq_norm_sq,Balanced.gram,
    Matrix.of_apply,if_true] at t
  nlinarith [norm_nonneg (p i)]

theorem score (eq : Matrix.gram ℝ p = Balanced.gram b) (S : Finset (Fin L)) :
    energy p S = Balanced.quad b (sign S) := by
  unfold energy Balanced.quad
  rw [← eq, Matrix.star_dotProduct_gram_mulVec,real_inner_self_eq_norm_sq]

/-- A strictly positive multiplier allows equality in the mean to be
recovered as equality at each row. -/
theorem tight_flat (hL : 2 ≤ L) (hp : IsUnitFamily p) (hit : Meets F w p z)
    (hs : s ∈ F) (pos : 0 < w s) (exactMean : w s * line L s (correlation p) = z) :
    Flat p s := by
  have good : ∀ S ∈ orbit L s, line L s (correlation p) ≤ energy p S := by
    intro S hS
    have sz := mem_orbit.mp hS
    have t := hit S (by rwa [sz])
    rw [sz, ← exactMean] at t
    exact le_of_mul_le_mul_left t pos
  have all := tight_rows hL hp good rfl
  intro S T a b
  exact (all _ (mem_orbit.mpr a)).trans (all _ (mem_orbit.mpr b)).symm


/-- The full additive Gram description for any flat interior layer,
without a prescribed centroid. -/
theorem flat_gram (hp : IsUnitFamily p) (flat : Flat p s) (inside : Interior L s) :
    ∃ b : Fin L → ℝ, Matrix.gram ℝ p = Balanced.gram b ∧
        (∑ i,b i) = (L:ℝ)*(1-correlation p) := by
  have four : (4:ℝ) ≤ L := by
    exact_mod_cast (show 4 ≤ L by unfold Interior at inside; omega)
  have nz : (L:ℝ)-2 ≠ 0 := by linarith
  let K := (L:ℝ)*correlation p/2
  let a := fun i => (⟪∑ j,p j,p i⟫-1-K)/((L:ℝ)-2)
  have coeff (i) : ((L:ℝ)-2)*a i = ⟪∑ j,p j,p i⟫-1-K := mul_div_cancel₀ _ nz
  have ident : ((L:ℝ)-1)*(2*K) = ‖∑ j,p j‖^2 - L := by
    have h : (L:ℝ)*((L:ℝ)-1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    unfold K correlation
    linear_combination div_mul_cancel₀ (‖∑ j,p j‖^2 - (L:ℝ)) h
  have sa : (∑ i,a i)=K := by
    apply mul_left_cancel₀ nz
    rw [Finset.mul_sum]
    simp_rw [coeff]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← inner_sum,real_inner_self_eq_norm_sq]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  refine ⟨fun i => 1-2*a i, ?_, ?_⟩
  · ext i j
    simp only [Matrix.gram_apply,Balanced.gram,Matrix.of_apply]
    split
    next eq => subst j; rw [real_inner_self_eq_norm_sq,hp i]; norm_num
    next ne =>
      have same (t : Fin L) (tt : i ≠ t) :
          ⟪p i,p t⟫ = (⟪p i,p j⟫ - a j) + a t := by
        by_cases h : t=j
        · subst t
          ring
        have e := common_difference hp flat inside h tt ne
        rw [inner_sub_right,inner_sub_right] at e
        apply mul_left_cancel₀ nz
        linarith [coeff t,coeff j]
      let U := univ.erase i
      have su : (U.card:ℝ) = (L:ℝ)-1 := by
        simp only [U,cast_card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      have id1 : ⟪p i,∑ j,p j⟫ = 1 + ∑ t∈U, ⟪p i,p t⟫ := by
        rw [inner_sum,← Finset.add_sum_erase _ (fun t => ⟪p i,p t⟫) (mem_univ i),
          real_inner_self_eq_norm_sq,hp i,one_pow]
      have id2 : a i + ∑ t∈U, a t = K := (Finset.add_sum_erase _ a (mem_univ i)).trans sa
      have id3 : (∑ t∈U, ⟪p i,p t⟫) =
          (∑ t∈U, ((⟪p i,p j⟫-a j)+a t)) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact same t (Ne.symm (mem_erase.mp ht).1)
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,su] at id3
      rw [real_inner_comm] at id1
      apply mul_left_cancel₀ (show (L:ℝ)-1 ≠ 0 by linarith)
      linarith [coeff i]
  · rw [sum_sub_distrib, ← mul_sum, sa]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold K
    ring

end JohnsonMix.Weighted
end

#print axioms JohnsonMix.Weighted.realize
#print axioms JohnsonMix.Weighted.gram_rank
#print axioms JohnsonMix.Weighted.score
#print axioms JohnsonMix.Weighted.flat_gram
#print axioms JohnsonMix.Weighted.tight_flat
