import Mathlib

/-!
# Rigidity from translated matchings

An algebraic certificate for the large-dimension side of the design
construction. The core is specified by its sign and orthogonality laws.
A linking edge is certified using the rows of just one core. No assumption
about an external spectrum or an unproved tensor theorem is needed here.

OpenAI Codex assisted with the proof and implementation. The design
energy method follows liyunyi, Paper IV, on symmetric 2-designs.
-/

open Finset
open scoped RealInnerProductSpace

namespace SparseDesigns

variable {ι R T E : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rows of a normalized Hadamard matrix after deleting the first row and column. -/
structure Core (ι R : Type) [Fintype ι] [DecidableEq ι] [Fintype R] where
  sign : R → ι → ℝ
  count : Fintype.card R = Fintype.card ι
  binary : ∀ r i, sign r i = 1 ∨ sign r i = -1
  balanced : ∀ r, ∑ i, sign r i = -1
  columns : ∀ i j, ∑ r, sign r i * sign r j =
    (if i = j then (Fintype.card ι : ℝ) + 1 else 0) - 1

noncomputable def vec (s : ι → ℝ) (p : ι → E) := ∑ i, s i • p i

/-- The signed row for the complement with j added (up to global sign).
The vector of this row is the old vector plus 2 pⱼ when sⱼ = -1. -/
def flip (s : ι → ℝ) (j i : ι) : ℝ := s i + if i = j then 2 else 0

lemma vec_flip (s : ι → ℝ) (p : ι → E) (j : ι) :
    vec (flip s j) p = vec s p + (2:ℝ) • p j := by
  simp [vec, flip, add_smul, sum_add_distrib, ite_smul]

/-- Reconstruct one coordinate from all signed outputs. -/
theorem synthesis (C : Core ι R) (p : ι → E) (j : ι) :
    ∑ r, C.sign r j • vec (C.sign r) p =
      ((Fintype.card ι : ℝ) + 1) • p j - ∑ i, p i := by
  unfold vec
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul, C.columns, sub_smul, one_smul]
  simp [Finset.sum_sub_distrib, ite_smul]

/-- Parseval with the constant row removed. -/
theorem energy (C : Core ι R) (p : ι → E) (unit : ∀ i, ‖p i‖ = 1) :
    (∑ r, ‖vec (C.sign r) p‖ ^ 2) + ‖∑ i, p i‖ ^ 2 =
      (Fintype.card ι : ℝ) * (Fintype.card ι + 1 : ℝ) := by
  have one (r : R) : ‖vec (C.sign r) p‖ ^ 2 =
      ∑ i, ⟪C.sign r i • vec (C.sign r) p, p i⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold vec
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [one]
  rw [sum_comm]
  simp_rw [← sum_inner, synthesis, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, unit]
  rw [Finset.sum_sub_distrib, ← inner_sum, real_inner_self_eq_norm_sq]
  simp [mul_add]

/-- Equality of the minimum with the mean forces centering and equal scores. -/
theorem saturate (C : Core ι R) (p : ι → E) (unit : ∀ i, ‖p i‖ = 1)
    (good : ∀ r, (Fintype.card ι : ℝ) + 1 ≤ ‖vec (C.sign r) p‖ ^ 2) :
    (∑ i, p i) = 0 ∧ ∀ r, ‖vec (C.sign r) p‖ ^ 2 = (Fintype.card ι : ℝ) + 1 := by
  have hw := energy C p unit
  have hs := Finset.sum_le_sum (s:=univ) (fun r _ => good r)
  have total : (∑ _ : R, ((Fintype.card ι : ℝ) + 1)) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)+1) := by simp [C.count,mul_add]
  have he : (∑ _ : R, ((Fintype.card ι : ℝ) + 1)) = ∑ r, ‖vec (C.sign r) p‖ ^ 2 := by
    exact le_antisymm hs (by linarith [sq_nonneg ‖∑ i, p i‖])
  constructor
  · apply norm_eq_zero.mp
    nlinarith only [hw,he,total]
  · intro r
    exact ((Finset.sum_eq_sum_iff_of_le (s:=univ) (fun a _ => good a)).mp he r (mem_univ _)).symm

structure Meets (C : Core ι R) (p : ι → E) : Prop where
  base : ∀ r, (Fintype.card ι : ℝ) + 1 ≤ ‖vec (C.sign r) p‖ ^ 2
  swap : ∀ r j, C.sign r j = -1 →
    (Fintype.card ι : ℝ) + 1 ≤ ‖vec (flip (C.sign r) j) p‖ ^ 2

/-- Every permitted one-coordinate flip is tight. -/
theorem forced_inner (C : Core ι R) (p : ι → E) (unit : ∀ i, ‖p i‖ = 1)
    (h : Meets C p) (r : R) (j : ι) (hj : C.sign r j = -1) :
    ⟪vec (C.sign r) p, p j⟫ = -1 := by
  obtain ⟨center,eq⟩ := saturate C p unit h.base
  let u := vec (C.sign r) p
  have lb (i : ι) (e : C.sign r i = -1) : -1 ≤ ⟪u, p i⟫ := by
    have a := h.swap r i e
    rw [vec_flip,norm_add_sq_real,real_inner_smul_right,norm_smul,unit,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),eq r] at a
    dsimp [u]; linarith
  let F := fun i => (1 - C.sign r i) * (⟪u,p i⟫ + 1)
  have pos (i : ι) : 0 ≤ F i := by
    unfold F
    rcases C.binary r i with e|e
    · simp [e]
    · rw [e]; linarith [lb i e]
  have hsum : (∑ i, F i) = 0 := by
    have expand (i : ι) : F i =
        ⟪u,p i⟫ + 1 - ⟪u,C.sign r i • p i⟫ - C.sign r i := by
      rw [real_inner_smul_right]; unfold F; ring
    simp_rw [expand, sum_sub_distrib, sum_add_distrib]
    rw [← inner_sum,← inner_sum,center,inner_zero_right,C.balanced]
    change 0 + (∑ _ : ι, (1:ℝ)) - ⟪u,u⟫ - (-1) = 0
    rw [real_inner_self_eq_norm_sq,show ‖u‖ ^ 2 = _ from eq r]
    simp
  have z := (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun i _ => pos i)).mp
    (by simpa only [Finset.sum_const_zero] using hsum.symm) j (mem_univ _)
  unfold F at z
  rw [hj] at z
  change ⟪u,p j⟫ = -1
  linarith


/-- The equality case propagates across one matching. -/
theorem propagate (C : Core ι R) (p : ι → E) (unit : ∀ i, ‖p i‖ = 1)
    (h : Meets C p) {j x y : ι} (xj : x ≠ j) (yj : y ≠ j)
    (link : ∀ r, C.sign r j = 1 → C.sign r x = C.sign r y) :
    ⟪p x,p j⟫ = ⟪p y,p j⟫ := by
  have score (z : ι) (hz : z ≠ j) :
      (∑ r, C.sign r z * (⟪vec (C.sign r) p,p j⟫ - C.sign r j)) =
      ((Fintype.card ι:ℝ)+1) * ⟪p z,p j⟫ + 1 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← real_inner_smul_left]
    rw [← sum_inner,synthesis,C.columns,if_neg hz,(saturate C p unit h.base).1]
    rw [sub_zero,real_inner_smul_left]
    ring
  have e : (∑ r, C.sign r x * (⟪vec (C.sign r) p,p j⟫ - C.sign r j)) =
      ∑ r, C.sign r y * (⟪vec (C.sign r) p,p j⟫ - C.sign r j) := by
    apply sum_congr rfl
    intro r _
    rcases C.binary r j with e|e
    · rw [link r e]
    · rw [forced_inner C p unit h r j e,e,sub_self,mul_zero,mul_zero]
  rw [score x xj,score y yj] at e
  exact mul_left_cancel₀ (by positivity : (Fintype.card ι:ℝ)+1 ≠ 0) (add_right_cancel e)

def Link (cores : T → Core ι R) (j x y : ι) : Prop :=
  x ≠ j ∧ y ≠ j ∧ ∃ t : T, ∀ r, (cores t).sign r j = 1 →
    (cores t).sign r x = (cores t).sign r y

def Connected (cores : T → Core ι R) : Prop :=
  ∀ j x y, x ≠ j → y ≠ j → Relation.ReflTransGen (Link cores j) x y

theorem rigid [Nonempty T] (cores : T → Core ι R) (conn : Connected cores)
    (p : ι → E) (unit : ∀ i, ‖p i‖ = 1) (h : ∀ t, Meets (cores t) p) :
    ∀ x j : ι, x ≠ j → ⟪p x,p j⟫ = -1 / ((Fintype.card ι:ℝ)-1) := by
  intro x j xj
  have common (y : ι) (yj : y ≠ j) : ⟪p x,p j⟫ = ⟪p y,p j⟫ := by
    have path := conn j x y xj yj
    clear yj
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨a,b,t,e⟩ := edge
      exact ih.trans (propagate _ p unit (h t) a b e)
  obtain ⟨t⟩ := ‹Nonempty T›
  have center := (saturate _ p unit (h t).base).1
  have single : 1 < Fintype.card ι :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨x,j,xj⟩
  have hsum := Finset.sum_erase_add univ (fun y => ⟪p y,p j⟫) (mem_univ j)
  have hh : (∑ y ∈ univ.erase j, ⟪p y,p j⟫) =
      (∑ _y : ι, ⟪p x,p j⟫) - ⟪p x,p j⟫ := by
    rw [eq_sub_iff_add_eq]
    calc
      _ = (∑ _y ∈ univ.erase j, ⟪p x,p j⟫) + ⟪p x,p j⟫ := by
        congr 1
        exact sum_congr rfl (fun y hy => (common y (mem_erase.mp hy).1).symm)
      _ = _ := sum_erase_add univ (fun _ => ⟪p x,p j⟫) (mem_univ j)
  rw [hh,← sum_inner univ p,center,inner_zero_left,real_inner_self_eq_norm_sq,unit,
    Finset.sum_const,card_univ,nsmul_eq_mul] at hsum
  have : 1 < (Fintype.card ι:ℝ) := by exact_mod_cast single
  apply (eq_div_iff (by linarith : (Fintype.card ι:ℝ)-1 ≠ 0)).mpr
  linarith

/-- A regular-simplex Gram matrix forces all but one point to be independent. -/
theorem simplex_independent {p : ι → E} (unit : ∀ i, ‖p i‖ = 1)
    {b : ℝ} (hb : b ≠ 1) (off : ∀ x j, x ≠ j → ⟪p x,p j⟫ = b) (o : ι) :
    LinearIndependent ℝ (fun i : {i // i ≠ o} => p i) := by
  rw [Fintype.linearIndependent_iff]
  intro g eq i
  have ht := congrArg (fun w : E => ⟪w,p i - p o⟫) eq
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at ht
  simp_rw [inner_sub_right] at ht
  rw [Finset.sum_eq_single i] at ht
  · rw [real_inner_self_eq_norm_sq,unit,off i o i.property,one_pow] at ht
    exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr (Ne.symm hb))
  · intro j _ ne
    rw [off j i (fun e => ne (Subtype.ext e)),off j o j.property,sub_self,mul_zero]
  · simp

theorem dimension_bound [Nonempty T] [Module.Finite ℝ E]
    (cores : T → Core ι R) (conn : Connected cores) (size : 1 < Fintype.card ι)
    (p : ι → E) (unit : ∀ i, ‖p i‖ = 1) (h : ∀ t, Meets (cores t) p) :
    Fintype.card ι - 1 ≤ Module.finrank ℝ E := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have pos : 1 < (Fintype.card ι:ℝ) := by exact_mod_cast size
  have ne : -1 / ((Fintype.card ι:ℝ)-1) ≠ 1 := by
    have : -1 / ((Fintype.card ι:ℝ)-1) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  have hli := simplex_independent unit ne (rigid cores conn p unit h) o
  have hc : Fintype.card {i // i ≠ o} = Fintype.card ι - 1 := by
    simp [Ne, Fintype.card_subtype_compl]
  rw [← hc]
  exact hli.fintype_card_le_finrank

end SparseDesigns

#print axioms SparseDesigns.energy
#print axioms SparseDesigns.rigid
#print axioms SparseDesigns.dimension_bound
