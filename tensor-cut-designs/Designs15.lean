import Core15
import JohnsonMix

/-! Concrete simple block families with the same parameters.
Each bit mask encodes a block. A one bit contributes a minus sign.
The high-dimensional family uses a block and all one-point extensions
of its complement. The low-dimensional family uses eighteen relabelings.
-/
namespace Designs15
open SparseDesigns Finset
open scoped RealInnerProductSpace

def row (m : ℕ) (i : V) : ℝ := (bitSign m i : ℝ)

def neighbors (m : ℕ) : List ℕ :=
  ((List.finRange 15).filter fun j => m.testBit j.val).map
    (fun j => (32767 ^^^ m) ||| (1 <<< j.val))

def large : List ℕ :=
  let start := base.toList ++ second.toList
  start ++ start.flatMap neighbors

def small : List ℕ := base.toList ++ others

def hits (family : List ℕ) (i j : V) :=
  family.countP (fun m => m.testBit i.val && m.testBit j.val)

def sizeEight (m : ℕ) := m < 32768 ∧ ∑ i, bitSign m i = -1

instance (m : ℕ) : Decidable (sizeEight m) := by unfold sizeEight; infer_instance

/-- Equal diagonal counts give replication 144, off-diagonal counts give
pair multiplicity 72. The sign sum -1 means precisely eight negative legs. -/
def IsDesign (family : List ℕ) : Prop :=
  family.length = 270 ∧ family.Nodup ∧
  family.all (fun m => decide (sizeEight m)) = true ∧
  ∀ i j : V, hits family i j = if i = j then 144 else 72

instance (f : List ℕ) : Decidable (IsDesign f) := by unfold IsDesign; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem large_parameters : IsDesign large := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem small_parameters : IsDesign small := by decide +kernel

set_option maxRecDepth 2500 in
theorem mem_core : ∀ (t : Bool) (i : V), baseMask t i ∈ large := by decide +kernel

set_option maxRecDepth 2500 in
theorem mem_base : ∀ i : V, baseMask false i ∈ small := by decide +kernel

def changeMask (t : Bool) (r j : V) : ℕ :=
  (32767 ^^^ baseMask t r) ||| (1 <<< j.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem flip_test : ∀ (t : Bool) (r j : V), signZ t r j = -1 →
    changeMask t r j ∈ large ∧
    ∀ i : V, bitSign (changeMask t r j) i =
      -(signZ t r i + if i = j then 2 else 0) := by
  decide +kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def AtCeiling (family : List ℕ) (p : V → E) : Prop :=
  (∀ i, ‖p i‖=1) ∧ ∀ m ∈ family, (16:ℝ) ≤ ‖vec (row m) p‖^2

theorem large_dimension [Module.Finite ℝ E] (p : V → E) (h : AtCeiling large p) :
    14 ≤ Module.finrank ℝ E := by
  apply lower_fourteen p h.1
  intro t
  constructor
  · intro r
    norm_num
    exact h.2 _ (mem_core t r)
  · intro r j e
    change (signZ t r j : ℝ) = -1 at e
    obtain ⟨mem,entry⟩ := flip_test t r j (by exact_mod_cast e)
    have neg : vec (row (changeMask t r j)) p = -vec (SparseDesigns.flip ((core t).sign r) j) p := by
      unfold vec
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← neg_smul]
      congr 1
      dsimp [row,SparseDesigns.flip,core]
      rw [entry]
      split <;> norm_num
    have le := h.2 _ mem
    rw [neg,norm_neg] at le
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,show (15:ℝ)+1 = 16 by norm_num]
    exact le

theorem upper_score (family : List ℕ) (first : ∀ i : V, baseMask false i ∈ family)
    (p : V → E) (unit : ∀ i, ‖p i‖ = 1) :
    ∃ m ∈ family, ‖vec (row m) p‖^2 ≤ 16 := by
  by_contra! bad
  have h : ∀ i, (Fintype.card V : ℝ)+1 ≤ ‖vec ((core false).sign i) p‖^2 := by
    intro i
    have b := (bad _ (first i)).le
    norm_num
    exact b
  have eq := (saturate (core false) p unit h).2 0
  have b := bad _ (first 0)
  change 16 < ‖vec ((core false).sign 0) p‖^2 at b
  rw [eq] at b
  norm_num at b

def ar (i : V) : ℤ := if phaseData[i.val]?.getD 0 = 0 then 2 else -1
def ai (i : V) : ℤ :=
  if phaseData[i.val]?.getD 0 = 0 then 0
  else if phaseData[i.val]?.getD 0 = 1 then 1 else -1

noncomputable def point (i : V) : ℂ :=
  ⟨(ar i : ℝ)/2,(ai i:ℝ)*Real.sqrt 3/2⟩

def planeScore (m : ℕ) : ℤ :=
  (∑ i, bitSign m i * ar i)^2 + 3*(∑ i, bitSign m i * ai i)^2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 7000000 in
theorem plane_test : small.all (fun m => decide (planeScore m = 64)) = true := by
  decide +kernel

theorem point_norm (i : V) : ‖point i‖=1 := by
  have h : ∀ x : V, ar x ^ 2 + 3 * ai x ^ 2 = 4 := by decide +kernel
  have eq : (ar i : ℝ) ^ 2 + 3 * (ai i:ℝ)^2 = 4 := by exact_mod_cast h i
  have q : ‖point i‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [point]
    linear_combination eq / 4 + (ai i : ℝ)^2 / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [norm_nonneg (point i)]

theorem plane_optimal : AtCeiling small point := by
  refine ⟨point_norm, ?_⟩
  intro m hm
  have test := of_decide_eq_true ((List.all_eq_true.mp plane_test) m hm)
  let a : ℝ := ∑ i, (bitSign m i:ℝ) * ar i
  let b : ℝ := ∑ i, (bitSign m i:ℝ) * ai i
  have norm : a^2 + 3*b^2 = 64 := by
    unfold planeScore at test
    dsimp [a,b]
    exact_mod_cast test
  have re : (vec (row m) point).re = a/2 := by
    simp only [vec,Complex.re_sum,Complex.smul_re,smul_eq_mul,point,row,a,
      Finset.sum_div,mul_div_assoc]
  have im : (vec (row m) point).im = b*Real.sqrt 3/2 := by
    simp only [vec,Complex.im_sum,Complex.smul_im,smul_eq_mul,point,row,b,
      Finset.sum_div,Finset.sum_mul,mul_div_assoc,mul_assoc]
  rw [Complex.sq_norm,Complex.normSq_apply,re,im]
  apply le_of_eq
  linear_combination -norm / 4 - b^2 / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

end Designs15

#print axioms Designs15.small_parameters
#print axioms Designs15.large_parameters
#print axioms Designs15.large_dimension
#print axioms Designs15.plane_optimal
