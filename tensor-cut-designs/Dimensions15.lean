import Designs15

/-! Exact dimensions for two simple 2-(15,8,72) designs. -/

namespace Designs15
open SparseDesigns Finset Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared threshold 16 expressed by the dimension of a witnessing real space. -/
def feasibleDimensions (fam : List ℕ) : Set ℕ :=
  {d | ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
         (_ : Module.Finite ℝ F), Module.finrank ℝ F = d ∧ ∃ p : V → F, AtCeiling fam p}

theorem first_core_center {fam : List ℕ}
    (base_mem : ∀ i : V, baseMask false i ∈ fam)
    (p : V → E) (h : AtCeiling fam p) : ∑ i, p i = 0 := by
  refine (saturate (core false) p h.1 ?_).1
  intro i
  norm_num
  exact h.2 _ (base_mem i)

theorem plane_lower [Module.Finite ℝ E] (p : V → E) (h : AtCeiling small p) :
    2 ≤ Module.finrank ℝ E := by
  classical
  have hn : p 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h.1]; norm_num)
  have : Nontrivial E := ⟨p 0,0,hn⟩
  have pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  by_contra! low
  have dim : Module.finrank ℝ E = 1 := by omega
  have sp : ℝ ∙ p 0 = ⊤ := (finrank_eq_one_iff_of_nonzero (p 0) hn).mp dim
  have col (i : V) : ∃ c : ℝ, c • p 0 = p i :=
    Submodule.mem_span_singleton.mp (show p i ∈ ℝ ∙ p 0 by rw [sp]; trivial)
  choose c hc using col
  have signs (i : V) : c i = 1 ∨ c i = -1 := by
    have s := congrArg norm (hc i)
    rw [norm_smul, Real.norm_eq_abs, h.1, h.1, mul_one] at s
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp s
  have zero : (∑ i, c i) = 0 := by
    have eq : (∑ i, c i) • p 0 = 0 := by
      rw [Finset.sum_smul]
      simp_rw [hc]
      exact first_core_center mem_base p h
    exact (smul_eq_zero.mp eq).resolve_right hn
  have split (i : V) : c i = 2*(if c i=1 then (1:ℝ) else 0) - 1 := by
    rcases signs i with a|a <;> rw [a] <;> norm_num
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => split i)
  rw [zero, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at eq
  simp only [Finset.sum_const,nsmul_eq_mul, mul_one, card_univ,Fintype.card_fin] at eq
  have parity : 2 * (univ.filter fun i => c i = 1).card = 15 := by
    exact_mod_cast (sub_eq_zero.mp eq.symm)
  omega

theorem small_minimum : IsLeast (feasibleDimensions small) 2 := by
  refine ⟨⟨ℂ,inferInstance,inferInstance,inferInstance,Complex.finrank_real_complex,
    point,plane_optimal⟩, ?_⟩
  rintro d ⟨F,i,j,k,rfl,p,h⟩
  exact plane_lower p h

/-- A centered placement of 15 points lies in the span of its last 14 points. -/
theorem span_fourteen (p : V → E) (hz : ∑ i, p i = 0) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W ≤ 14 ∧ ∀ i, p i ∈ W := by
  let q : {i : V // i ≠ 0} → E := fun i => p i
  let W := Submodule.span ℝ (Set.range q)
  have card : Fintype.card {i : V // i ≠ 0} = 14 := by
    simp [Ne,Fintype.card_subtype_compl]
  have bound : Module.finrank ℝ W ≤ 14 := by
    rw [← card]
    exact finrank_range_le_card q
  have hi (i : V) (hne : i ≠ 0) : p i ∈ W :=
    Submodule.subset_span (show p i ∈ Set.range q from ⟨⟨i,hne⟩,rfl⟩)
  refine ⟨W,bound,?_⟩
  intro i
  by_cases e : i = 0
  · subst i
    have total : (∑ i ∈ univ.erase 0, p i) + p 0 = 0 :=
      (sum_erase_add univ p (mem_univ 0)).trans hz
    rw [show p 0 = -(∑ i ∈ univ.erase 0, p i) from eq_neg_of_add_eq_zero_right total]
    exact W.neg_mem (Submodule.sum_mem W (fun j hj => hi _ (mem_erase.mp hj).1))
  · exact hi i e

theorem hit_simplex :
    ∃ p : V → EuclideanSpace ℝ V, AtCeiling large p := by
  obtain ⟨p,unit,gram⟩ := JohnsonMix.equicorrelated (L:=15) (c:=-1/14)
    (by decide) (by norm_num [JohnsonMix.lower])
  refine ⟨p,unit,?_⟩
  intro m hm
  have row_sum : ∑ i, row m i = -1 := by
    have eq := (of_decide_eq_true (List.all_eq_true.mp large_parameters.2.2.1 m hm)).2
    unfold row
    exact_mod_cast eq
  have binary (i : V) : row m i * row m i = 1 := by
    unfold row bitSign
    split <;> norm_num
  unfold vec
  rw [JohnsonMix.row_of_gram gram _ binary, row_sum]
  norm_num

theorem large_minimum : IsLeast (feasibleDimensions large) 14 := by
  obtain ⟨p,h⟩ := hit_simplex
  have center := first_core_center (mem_core false) p h
  obtain ⟨W,dim,mem⟩ := span_fourteen p center
  let q : V → W := fun i => ⟨p i,mem i⟩
  have ok : AtCeiling large q := by
    refine ⟨fun i => h.1 i,?_⟩
    intro m hm
    have eq : ((vec (row m) q : W) : EuclideanSpace ℝ V) = vec (row m) p := by
      simp [vec,q]
    change 16 ≤ ‖((vec (row m) q : W) : EuclideanSpace ℝ V)‖^2
    rw [eq]
    exact h.2 m hm
  have equality := le_antisymm dim (large_dimension q ok)
  refine ⟨⟨W,inferInstance,inferInstance,inferInstance,equality,q,ok⟩,?_⟩
  rintro d ⟨F,i,j,k,rfl,p',h'⟩
  exact large_dimension p' h'

/-- Any unit placement, in any dimension, has an original row with score at most 16. -/
theorem common_upper (p : V → E) (unit : ∀ i, ‖p i‖ = 1) :
    (∃ m ∈ small, ‖vec (row m) p‖^2 ≤ 16) ∧
    (∃ m ∈ large, ‖vec (row m) p‖^2 ≤ 16) :=
  ⟨upper_score small mem_base p unit, upper_score large (mem_core false) p unit⟩

/-- The matching parameters do not determine the minimum optimal dimension. -/
theorem separation :
    IsDesign small ∧ IsDesign large ∧
    IsLeast (feasibleDimensions small) 2 ∧ IsLeast (feasibleDimensions large) 14 :=
  ⟨small_parameters, large_parameters, small_minimum, large_minimum⟩

end Designs15

#print axioms Designs15.common_upper
#print axioms Designs15.separation
