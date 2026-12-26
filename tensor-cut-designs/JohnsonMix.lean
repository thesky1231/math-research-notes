import Mathlib

/-!
# Mixed Johnson orbits of signed sums of unit vectors

This file deals with the geometric optimization in Open Problem 4.2(1)
of liyunyi, "The Johnson-Scheme Phase Transition in Euclidean and
Arithmetic Tensor Geometry", https://zenodo.org/records/25317851 .

The single-orbit identity below is the content of that paper's Theorem 1.1.
This independent Mathlib proof uses permutation symmetry of the sum of
the outer products of the sign rows. The author's separate development
is at https://github.com/earthking11/aimath/blob/main/ATG/JohnsonPhaseTransition.lean
(MIT, copyright 2026 earthking11). No code from that repository is imported
or reproduced here.

The upper bounds allow arbitrary real inner product spaces. All extrema
are attained in Euclidean dimension at most L. The results are statements
about signed sums, with no tensor price or complexity assumption.
-/

noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

/-- The complete layer of weight s, including the one-element layers at 0 and L. -/
def orbit (L s : ℕ) : Finset (Finset (Fin L)) := powersetCard s univ

theorem mem_orbit {L s : ℕ} {S : Finset (Fin L)} :
    S ∈ orbit L s ↔ S.card = s := by simp [orbit,mem_powersetCard]

theorem orbit_ne {L s : ℕ} (hs : s ≤ L) : (orbit L s).Nonempty := by
  simpa [orbit,powersetCard_nonempty] using hs

def sign {L : ℕ} (S : Finset (Fin L)) (i : Fin L) : ℝ := if i ∈ S then -1 else 1

def delta (L s : ℕ) : ℝ := ((L:ℝ)-2*s)^2-L

def lower (L : ℕ) : ℝ := -1 / ((L:ℝ)-1)

/-- The squared norm of a signed sum with common off-diagonal correlation c. -/
def line (L s : ℕ) (c : ℝ) := (L:ℝ) + delta L s * c

theorem lower_nonpos {L : ℕ} (hL : 2 ≤ L) : lower L ≤ 0 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)

theorem lower_lt_zero {L : ℕ} (hL : 2 ≤ L) : lower L < 0 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

section Orbit
variable {L s : ℕ}

theorem sign_sum (S : Finset (Fin L)) :
    (∑ i, sign S i) = (L:ℝ) - 2*S.card := by
  have point (i : Fin L) : sign S i = 1 - 2 * (if i∈S then (1:ℝ) else 0) := by
    by_cases h : i∈S <;> norm_num [sign,h]
  simp_rw [point]
  rw [sum_sub_distrib,← Finset.mul_sum]
  simp

theorem sign_square (S : Finset (Fin L)) (i : Fin L) :
    sign S i * sign S i = 1 := by unfold sign; split <;> norm_num

private theorem sign_pair_sum (S : Finset (Fin L)) :
    (∑ i, ∑ j, sign S i * sign S j) = ((L:ℝ)-2*S.card)^2 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,sign_sum,pow_two]

private def kernel (s : ℕ) (i j : Fin L) : ℝ :=
  ∑ S ∈ orbit L s, sign S i * sign S j

private theorem kernel_perm (e : Equiv.Perm (Fin L)) (i j : Fin L) :
    kernel s (e i) (e j) = kernel s i j := by
  symm
  apply Finset.sum_nbij' (fun S => S.map e.toEmbedding)
      (fun S => S.map e.symm.toEmbedding)
  · intro S h
    simpa [mem_orbit] using h
  · intro S h
    simpa [mem_orbit] using h
  · intro S _
    ext k
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  · intro S _
    ext k
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  · intro S _
    simp [sign]

private theorem off_diagonal {i j u v : Fin L} (h : i ≠ j) (k : u ≠ v) :
    kernel s i j = kernel s u v := by
  let e := Equiv.swap i u
  have ei : e i = u := Equiv.swap_apply_left _ _
  have ne : u ≠ e j := fun eq => h (e.injective (ei.trans eq))
  rw [← kernel_perm (s:=s) e i j,ei,← kernel_perm (s:=s) (Equiv.swap (e j) v) u (e j),
    Equiv.swap_apply_of_ne_of_ne ne k,Equiv.swap_apply_left]

private theorem contract (hL : 2 ≤ L) (s : ℕ) :
    ∃ b : ℝ, ∀ A : Fin L → Fin L → ℝ, (∀ i, A i i = 1) →
    (∑ S ∈ orbit L s, ∑ i, ∑ j, sign S i * sign S j * A i j) =
      b * (∑ i, ∑ j, A i j) + (L:ℝ) * ((orbit L s).card - b) := by
  let u : Fin L := ⟨0,by omega⟩
  let v : Fin L := ⟨1,by omega⟩
  have ne : u ≠ v := by simp [u,v]
  let b := kernel s u v
  refine ⟨b,?_⟩
  intro A diag
  have pair (i j : Fin L) :
      (∑ S ∈ orbit L s, sign S i * sign S j * A i j) =
       b*A i j + (if i=j then ((orbit L s).card:ℝ)-b else 0) := by
    rw [← Finset.sum_mul]
    by_cases h : i=j
    · subst j
      simp [sign_square,diag]
    · rw [if_neg h, add_zero]
      exact congrArg (fun z => z * A i j) (off_diagonal (s:=s) h ne)
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=orbit L s) (t:=univ), pair, Finset.sum_add_distrib]
  simp [← Finset.mul_sum,mul_sub]

end Orbit

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s : ℕ}

/-- A row of weight S.card acts by flipping precisely the signs in S. -/
def energy (p : Fin L → E) (S : Finset (Fin L)) : ℝ :=
  ‖∑ i, sign S i • p i‖ ^ 2

/-- The mean inner product over ordered pairs of distinct indices. -/
def correlation (p : Fin L → E) : ℝ :=
  (‖∑ i, p i‖^2 - L) / ((L:ℝ)*((L:ℝ)-1))

def IsUnitFamily (p : Fin L → E) : Prop := ∀ i, ‖p i‖ = 1

omit [InnerProductSpace ℝ E] in
theorem correlation_mem (hL : 2 ≤ L) {p : Fin L → E} (hp : IsUnitFamily p) :
    correlation p ∈ Set.Icc (lower L) 1 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have pos : (0:ℝ) < L := by linarith
  have pos' : 0 < (L:ℝ)-1 := by linarith
  have b : ‖∑ i, p i‖ ≤ (L:ℝ) := by
    have h (i : Fin L) : ‖p i‖ = 1 := hp i
    simpa [h] using norm_sum_le univ p
  have t := pow_le_pow_left₀ (norm_nonneg _) b 2
  unfold lower correlation
  constructor
  · apply (le_div_iff₀ (mul_pos pos pos')).mpr
    rw [← mul_assoc, mul_right_comm,div_mul_cancel₀ _ pos'.ne']
    linarith [sq_nonneg ‖∑ i, p i‖]
  · apply (div_le_iff₀ (mul_pos pos pos')).mpr
    linarith

private theorem expand (p : Fin L → E) (S : Finset (Fin L)) :
    energy p S = ∑ i, ∑ j, sign S i * sign S j * ⟪p i,p j⟫ := by
  rw [energy,← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

/-- Symmetry of one complete level gives its exact affine mean. -/
theorem orbit_sum (hL : 2 ≤ L) (s : ℕ) {p : Fin L → E} (hp : IsUnitFamily p) :
    (∑ S ∈ orbit L s, energy p S) =
      ((orbit L s).card:ℝ) * line L s (correlation p) := by
  obtain ⟨b,rule⟩ := contract hL s
  have gram := rule (fun i j => ⟪p i,p j⟫)
    (fun i => by rw [real_inner_self_eq_norm_sq,hp i]; norm_num)
  have flat := rule (fun _ _ => (1:ℝ)) (fun _ => rfl)
  simp only [mul_one,sign_pair_sum] at flat
  have orbitId : (∑ S ∈ orbit L s, ((L:ℝ)-2*S.card)^2) =
      ((orbit L s).card:ℝ) * ((L:ℝ)-2*s)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun S h => by rw [mem_orbit.mp h]
  rw [orbitId] at flat
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at flat
  have id : ((orbit L s).card:ℝ) * delta L s = b * ((L:ℝ)*((L:ℝ)-1)) := by
    unfold delta
    linarith
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hn : ((L:ℝ)*((L:ℝ)-1)) ≠ 0 := by nlinarith
  simp_rw [expand]
  rw [gram]
  have e : (∑ i, ∑ j, ⟪p i,p j⟫) = ‖∑ i, p i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum]
  rw [e,line,correlation,mul_add,← mul_assoc,id,mul_assoc b,
    mul_div_cancel₀ _ hn]
  ring

end Hilbert
end JohnsonMix
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

/-- A constant off-diagonal Gram matrix can be realized in R^L throughout
the closed interval between the simplex and the collinear configuration. -/
theorem equicorrelated {L : ℕ} (hL : 2 ≤ L) {c : ℝ}
    (hc : c ∈ Set.Icc (lower L) 1) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin L),
      (∀ i, ‖p i‖ = 1) ∧ ∀ i j, ⟪p i,p j⟫ = if i=j then 1 else c := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have pos : (0:ℝ) < L := by linarith
  have lo := (div_le_iff₀ (show (0:ℝ)<L-1 by linarith)).mp hc.1
  let a := Real.sqrt (1-c)
  let d := Real.sqrt (1+((L:ℝ)-1)*c)
  let b := (d-a)/L
  have ha : a^2=1-c := Real.sq_sqrt (sub_nonneg.mpr hc.2)
  have hd : d^2=1+((L:ℝ)-1)*c := Real.sq_sqrt (by linarith)
  have hb : (L:ℝ)*b=d-a := mul_div_cancel₀ _ pos.ne'
  have off : 2*a*b+(L:ℝ)*b^2=c := by
    apply mul_left_cancel₀ pos.ne'
    calc
      _ = (a + (L:ℝ)*b)^2-a^2 := by ring
      _ = _ := by rw [hb,show a+(d-a)=d by ring,hd,ha]; ring
  let e : Fin L → EuclideanSpace ℝ (Fin L) := fun i => EuclideanSpace.single i 1
  let u := ∑ i, e i
  have orth (i j : Fin L) : ⟪e i,e j⟫ = if i=j then 1 else 0 := by
    simp [e,EuclideanSpace.inner_single_left,EuclideanSpace.single,PiLp.single_apply]
  have eu (i : Fin L) : ⟪e i,u⟫ = 1 := by simp [u,inner_sum,orth]
  have ue (i : Fin L) : ⟪u,e i⟫ = 1 := by simp [u,sum_inner,orth]
  have uu : ⟪u,u⟫ = (L:ℝ) := by
    calc
      _ = ∑ i, ⟪e i,u⟫ := sum_inner _ _ _
      _ = _ := by simp [eu]
  let p := fun i => a • e i + b • u
  have gram (i j : Fin L) : ⟪p i,p j⟫ = if i=j then 1 else c := by
    simp only [p,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      orth,eu,ue,uu]
    split <;> linarith
  refine ⟨p,?_,gram⟩
  intro i
  have hi := gram i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at hi
  nlinarith [norm_nonneg (p i)]

/-- Signed sums for any finite index type and any constant-correlation family. -/
theorem row_of_gram {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ι → E} {c : ℝ}
    (gram : ∀ i j, ⟪p i,p j⟫ = if i=j then 1 else c)
    (u : ι → ℝ) (unit : ∀ i, u i * u i = 1) :
    ‖∑ i, u i • p i‖ ^ 2 = (1-c) * (Fintype.card ι:ℝ) + c * (∑ i,u i)^2 := by
  have term (i j : ι) : u i*(u j*⟪p i,p j⟫) =
      (if i=j then 1-c else 0) + c*(u i*u j) := by
    rw [gram]
    by_cases e : i=j
    · subst j
      simp [unit]
    · rw [if_neg e,if_neg e]
      ring
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,
    real_inner_smul_right]
  simp_rw [show ∀ i j, u j*(u i*⟪p i,p j⟫) =
      (if i=j then 1-c else 0) + c*(u i*u j) by
    intro i j; rw [mul_left_comm]; exact term i j]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [← Finset.sum_mul]
  ring

theorem constant_levels {L : ℕ} (hL : 2 ≤ L) {c : ℝ}
    (hc : c ∈ Set.Icc (lower L) 1) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin L), IsUnitFamily p ∧
      ∀ S : Finset (Fin L), energy p S = line L S.card c := by
  obtain ⟨p,hp,gram⟩ := equicorrelated hL hc
  refine ⟨p,hp,?_⟩
  intro S
  unfold energy
  rw [row_of_gram gram (sign S) (sign_square S),Fintype.card_fin,sign_sum]
  unfold line delta
  ring

end JohnsonMix
end

noncomputable section
namespace JohnsonMix.Affine
open Finset

/-! A finite closed formula for the maximum of a lower envelope on [l,r].
Increasing and decreasing constraints are allowed in arbitrary numbers.
A horizontal constraint is included in the individual ceilings. -/

variable (F : Finset ℕ) (A B : ℕ → ℝ) (l r : ℝ)

def rise := F.filter (fun i => 0 < B i)
def fall := F.filter (fun i => B i < 0)

def peak (i : ℕ) : ℝ := max (A i + B i*l) (A i + B i*r)

/-- Intersection height, used only if B i > 0 > B j. -/
def meet (i j : ℕ) : ℝ := (B i*A j - B j*A i) / (B i-B j)

def ceilings : Finset ℝ :=
  F.image (peak A B l r) ∪
    ((rise F B) ×ˢ (fall F B)).image (fun p => meet A B p.1 p.2)

theorem ceilings_ne (hF : F.Nonempty) : (ceilings F A B l r).Nonempty := by
  obtain ⟨i,hi⟩ := hF
  exact ⟨_,mem_union.mpr (Or.inl (mem_image_of_mem _ hi))⟩

def optimum (hF : F.Nonempty) := (ceilings F A B l r).min' (ceilings_ne F A B l r hF)

/-- The maximum of the rising lower bounds, including the left endpoint. -/
def firstPoint (z : ℝ) : ℝ :=
  (insert l ((rise F B).image (fun i => (z-A i)/B i))).max' (by simp)

/-- The minimum of the falling upper bounds, including the right endpoint. -/
def lastPoint (z : ℝ) (r : ℝ) : ℝ :=
  (insert r ((fall F B).image (fun i => (z-A i)/B i))).min' (by simp)

variable {F A B l r}

private theorem compare {i j : ℕ} {z : ℝ} (pi : 0 < B i) (nj : B j < 0) :
    (z-A i)/B i ≤ (z-A j)/B j ↔ z ≤ meet A B i j := by
  have pos : 0 < B i - B j := by linarith
  rw [le_div_iff_of_neg nj,div_mul_eq_mul_div,le_div_iff₀ pi,meet,le_div_iff₀ pos]
  constructor <;> intro h <;> linarith

private theorem right_peak {i : ℕ} (hl : l ≤ r) (p : 0 ≤ B i) :
    peak A B l r i = A i + B i*r :=
  max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left hl p) _)

private theorem left_peak {i : ℕ} (hl : l ≤ r) (p : B i ≤ 0) :
    peak A B l r i = A i + B i*l :=
  max_eq_left (add_le_add_right (mul_le_mul_of_nonpos_left hl p) _)

theorem threshold_upper (hF : F.Nonempty) {z c : ℝ} (hc : c ∈ Set.Icc l r)
    (h : ∀ i ∈ F, z ≤ A i + B i*c) : z ≤ optimum F A B l r hF := by
  apply Finset.le_min'
  intro a mem
  rcases Finset.mem_union.mp mem with m|m
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    rcases le_total 0 (B i) with p|p
    · exact le_trans (h i hi) (le_trans
        (show A i + B i*c ≤ A i + B i*r by gcongr; exact hc.2) (le_max_right _ _))
    · exact le_trans (h i hi) (le_trans
        (add_le_add_right (mul_le_mul_of_nonpos_left hc.1 p) _) (le_max_left _ _))
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp m
    obtain ⟨ri,fj⟩ := mem_product.mp hij
    obtain ⟨hi,pi⟩ := mem_filter.mp ri
    obtain ⟨hj,nj⟩ := mem_filter.mp fj
    apply (compare pi nj).mp
    apply le_trans (b:=c)
    · rw [div_le_iff₀ pi]
      linarith [h i hi]
    · rw [le_div_iff_of_neg nj]
      linarith [h j hj]

/-- Every feasible parameter is at least this explicit left endpoint. -/
theorem first_le {z c : ℝ} (lc : l ≤ c)
    (h : ∀ i ∈ F, z ≤ A i + B i*c) : firstPoint F A B l z ≤ c := by
  apply Finset.max'_le
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|m
  · exact lc
  · obtain ⟨i,ri,rfl⟩ := mem_image.mp m
    obtain ⟨hi,pi⟩ := mem_filter.mp ri
    rw [div_le_iff₀ pi]
    linarith [h i hi]

theorem le_last {z c : ℝ} (cr : c ≤ r)
    (h : ∀ i ∈ F, z ≤ A i + B i*c) : c ≤ lastPoint F A B z r := by
  apply Finset.le_min'
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|m
  · exact cr
  · obtain ⟨i,fi,rfl⟩ := mem_image.mp m
    obtain ⟨hi,ni⟩ := mem_filter.mp fi
    rw [le_div_iff_of_neg ni]
    linarith [h i hi]

/-- All parameters meeting a given feasible height form a closed interval,
whose endpoints are elementary expressions in the input data. -/
theorem interval (hF : F.Nonempty) (lr : l ≤ r) {z : ℝ}
    (hz : z ≤ optimum F A B l r hF) :
    firstPoint F A B l z ≤ lastPoint F A B z r ∧
    ∀ c : ℝ, (c ∈ Set.Icc l r ∧ ∀ i ∈ F, z ≤ A i+B i*c) ↔
      c ∈ Set.Icc (firstPoint F A B l z) (lastPoint F A B z r) := by
  have peakBound (i : ℕ) (hi : i∈F) : z ≤ peak A B l r i :=
    le_trans hz (Finset.min'_le _ _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hi))))
  have join (i j : ℕ) (ri : i ∈ rise F B) (fj : j ∈ fall F B) : z ≤ meet A B i j :=
    le_trans hz (Finset.min'_le _ _ (mem_union.mpr (Or.inr
      (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨ri,fj⟩,rfl⟩))))
  have low : l ≤ firstPoint F A B l z := Finset.le_max' _ _ (mem_insert_self _ _)
  have high : lastPoint F A B z r ≤ r := Finset.min'_le _ _ (mem_insert_self _ _)
  have left (i : ℕ) (ri : i ∈ rise F B) : (z-A i)/B i ≤ firstPoint F A B l z :=
    by
      unfold firstPoint
      apply Finset.le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨i,ri,rfl⟩)
  have right (j : ℕ) (fj : j ∈ fall F B) : lastPoint F A B z r ≤ (z-A j)/B j :=
    by
      unfold lastPoint
      apply Finset.min'_le
      exact mem_insert_of_mem (mem_image.mpr ⟨j,fj,rfl⟩)
  constructor
  · apply Finset.max'_le
    intro u hu
    apply Finset.le_min'
    intro v hv
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact lr
    · obtain ⟨j,fj,rfl⟩ := mem_image.mp hv
      obtain ⟨hj,nj⟩ := mem_filter.mp fj
      have t := peakBound j hj
      rw [left_peak lr nj.le] at t
      rw [le_div_iff_of_neg nj]
      linarith
    · obtain ⟨i,ri,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,pi⟩ := mem_filter.mp ri
      have t := peakBound i hi
      rw [right_peak lr pi.le] at t
      rw [div_le_iff₀ pi]
      linarith
    · obtain ⟨i,ri,rfl⟩ := mem_image.mp hu
      obtain ⟨j,fj,rfl⟩ := mem_image.mp hv
      exact (compare (mem_filter.mp ri).2 (mem_filter.mp fj).2).mpr (join i j ri fj)
  · intro c
    constructor
    · rintro ⟨hc,h⟩
      exact ⟨first_le hc.1 h,le_last hc.2 h⟩
    · intro hc
      refine ⟨⟨low.trans hc.1,hc.2.trans high⟩,?_⟩
      intro i hi
      rcases lt_trichotomy 0 (B i) with pi|zi|ni
      · have t := (div_le_iff₀ pi).mp ((left i (mem_filter.mpr ⟨hi,pi⟩)).trans hc.1)
        linarith
      · have t := peakBound i hi
        simpa [peak,← zi] using t
      · have t := (le_div_iff_of_neg ni).mp (hc.2.trans (right i (mem_filter.mpr ⟨hi,ni⟩)))
        linarith

theorem maximum (hF : F.Nonempty) (lr : l ≤ r) :
    ∃ c ∈ Set.Icc l r, ∀ i ∈ F, optimum F A B l r hF ≤ A i+B i*c := by
  obtain ⟨ok,rule⟩ := interval (A:=A) (B:=B) hF lr le_rfl
  exact ⟨_,(rule _).mpr ⟨le_rfl,ok⟩⟩

end JohnsonMix.Affine
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

variable {L : ℕ} {F : Finset ℕ} {w : ℕ → ℝ}

/-- All active layers must be nonempty. The set F itself may be empty. -/
def Valid (L : ℕ) (F : Finset ℕ) : Prop := ∀ s ∈ F, s ≤ L

/-- Layer multipliers w apply to the squared norms. -/
def Meets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : Finset ℕ) (w : ℕ → ℝ)
    (p : Fin L → E) (z : ℝ) : Prop :=
  ∀ S : Finset (Fin L), S.card ∈ F → z ≤ w S.card * energy p S

/-- Guaranteed lower bounds, allowing every finite real Euclidean dimension. -/
def guarantees (L : ℕ) (F : Finset ℕ) (w : ℕ → ℝ) : Set ℝ :=
  {z | ∃ D : ℕ, ∃ p : Fin L → EuclideanSpace ℝ (Fin D),
    IsUnitFamily p ∧ Meets F w p z}

theorem average_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hL : 2 ≤ L) (valid : Valid L F)
    {p : Fin L → E} (hp : IsUnitFamily p) {z : ℝ} (hz : Meets F w p z) :
    ∀ s ∈ F, z ≤ w s * line L s (correlation p) := by
  intro s hs
  have pos : (0:ℝ) < (orbit L s).card := by
    exact_mod_cast Finset.card_pos.mpr (orbit_ne (valid s hs))
  have all : (∑ _S ∈ orbit L s, z) ≤ ∑ S ∈ orbit L s, w s * energy p S := by
    apply Finset.sum_le_sum
    intro S mem
    have e := mem_orbit.mp mem
    simpa only [e] using hz S (by rw [e]; exact hs)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,orbit_sum hL s hp] at all
  exact le_of_mul_le_mul_left (by rw [mul_left_comm _ (w s)]; exact all) pos

/-- Exact reduction of all layer constraints to one closed interval.
Every feasible parameter gives a realization in dimension L. -/
theorem guarantee_iff (hL : 2 ≤ L) (valid : Valid L F) (w : ℕ → ℝ) (z : ℝ) :
    z ∈ guarantees L F w ↔
      ∃ c ∈ Set.Icc (lower L) 1, ∀ s ∈ F, z ≤ w s * line L s c := by
  constructor
  · rintro ⟨D,p,hp,hz⟩
    exact ⟨correlation p,correlation_mem hL hp,average_bound hL valid hp hz⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨p,hp,e⟩ := constant_levels hL hc
    refine ⟨L,p,hp,?_⟩
    intro S hs
    rw [e]
    exact h _ hs

def intercept (L : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ := w s * L
def slope (L : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ := w s * delta L s

/-- A finite closed formula. Take the smallest of the separate one-layer
maxima and the intersection heights of oppositely sloped pairs. -/
def weightedValue (L : ℕ) (F : Finset ℕ) (w : ℕ → ℝ) (hF : F.Nonempty) : ℝ :=
  Affine.optimum F (intercept L w) (slope L w) (lower L) 1 hF

private theorem line_expand (L s : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    w s * line L s c = intercept L w s + slope L w s * c := by
  unfold line intercept slope
  ring

/-- Sharp weighted value for any nonempty collection of complete levels.
This includes zero multipliers, horizontal lines and endpoint levels.
Even real multipliers of either sign are allowed in the squared-score model. -/
theorem weighted_maximum (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty) (w : ℕ → ℝ) :
    IsGreatest (guarantees L F w) (weightedValue L F w hF) := by
  have lr : lower L ≤ 1 := (lower_nonpos hL).trans zero_le_one
  constructor
  · rw [guarantee_iff hL valid,weightedValue]
    simp_rw [line_expand]
    exact Affine.maximum hF lr
  · intro z hz
    rw [guarantee_iff hL valid] at hz
    obtain ⟨c,hc,h⟩ := hz
    simp_rw [line_expand] at h
    exact Affine.threshold_upper hF hc h

/-- The full closed interval of optimal average correlations. -/
theorem optimal_interval (hL : 2 ≤ L) (hF : F.Nonempty) (w : ℕ → ℝ) :
    let z := weightedValue L F w hF
    let a := Affine.firstPoint F (intercept L w) (slope L w) (lower L) z
    let b := Affine.lastPoint F (intercept L w) (slope L w) z 1
    a ≤ b ∧ ∀ c : ℝ, (c ∈ Set.Icc (lower L) 1 ∧ ∀ s ∈ F, z ≤ w s * line L s c) ↔
      c ∈ Set.Icc a b := by
  dsimp only
  simp_rw [line_expand]
  exact Affine.interval hF ((lower_nonpos hL).trans zero_le_one) le_rfl

/-- The smallest layer score at one parameter. -/
def envelope (L : ℕ) (F : Finset ℕ) (hF : F.Nonempty) (c : ℝ) : ℝ :=
  F.inf' hF (fun s => line L s c)

def value (L : ℕ) (F : Finset ℕ) (hF : F.Nonempty) : ℝ :=
  max (L:ℝ) (max (envelope L F hF (lower L)) (envelope L F hF 1))

private theorem constant_candidate (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    {c : ℝ} (hc : c ∈ Set.Icc (lower L) 1) :
    envelope L F hF c ∈ guarantees L F (fun _ => 1) := by
  rw [guarantee_iff hL valid]
  refine ⟨c,hc,?_⟩
  intro s hs
  rw [one_mul]
  exact Finset.inf'_le (fun i => line L i c) hs

private theorem orthogonal_candidate (hL : 2 ≤ L) (valid : Valid L F) :
    (L:ℝ) ∈ guarantees L F (fun _ => 1) := by
  rw [guarantee_iff hL valid]
  exact ⟨0,⟨lower_nonpos hL,zero_le_one⟩,fun s _ => by simp [line]⟩

/-- Open Problem 4.2(1), in squared norms. For any number of complete orbits
it suffices to compare the orthogonal family, the regular simplex and the
collinear family. No cap radius search is needed. -/
theorem unweighted_maximum (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty) :
    IsGreatest (guarantees L F (fun _ => 1)) (value L F hF) := by
  have lr : lower L ≤ 1 := (lower_nonpos hL).trans zero_le_one
  constructor
  · have max_mem {a b : ℝ} {T : Set ℝ} (ha : a ∈ T) (hb : b ∈ T) : max a b ∈ T := by
      rcases le_total a b with e|e
      · rwa [max_eq_right e]
      · rwa [max_eq_left e]
    exact max_mem (orthogonal_candidate hL valid)
      (max_mem (constant_candidate hL valid hF ⟨le_rfl,lr⟩)
        (constant_candidate hL valid hF ⟨lr,le_rfl⟩))
  · intro z hz
    obtain ⟨c,hc,h⟩ := (guarantee_iff hL valid _ _).mp hz
    simp only [one_mul] at h
    by_cases small : z ≤ (L:ℝ)
    · exact small.trans (le_max_left _ _)
    have rise (s : ℕ) (hs : s ∈ F) : 0 < delta L s * c := by
      have t := h s hs
      unfold line at t
      linarith
    apply le_trans _ (le_max_right _ _)
    rcases le_total c 0 with neg|pos
    · apply le_trans _ (le_max_left _ _)
      apply Finset.le_inf'
      intro s hs
      have d : delta L s ≤ 0 := by
        by_contra! gt
        exact not_le_of_gt (rise s hs) (mul_nonpos_of_nonneg_of_nonpos gt.le neg)
      exact (h s hs).trans (add_le_add_right (mul_le_mul_of_nonpos_left hc.1 d) _)
    · apply le_trans _ (le_max_right _ _)
      apply Finset.le_inf'
      intro s hs
      have d : 0 ≤ delta L s := by
        by_contra! lt
        exact not_le_of_gt (rise s hs) (mul_nonpos_of_nonpos_of_nonneg lt.le pos)
      exact (h s hs).trans (add_le_add_right (mul_le_mul_of_nonneg_left hc.2 d) _)

/-- Two opposite phases, with critical equality permitted, force the
orthogonal value irrespective of the other active layers. -/
theorem mixed_maximum (hL : 2 ≤ L) (valid : Valid L F)
    {i j : ℕ} (hi : i∈F) (hj : j∈F) (neg : delta L i ≤ 0) (pos : 0 ≤ delta L j) :
    IsGreatest (guarantees L F (fun _ => 1)) (L:ℝ) := by
  refine ⟨orthogonal_candidate hL valid,?_⟩
  intro z hz
  obtain ⟨c,_,h⟩ := (guarantee_iff hL valid _ _).mp hz
  simp only [one_mul,line] at h
  rcases le_total c 0 with a|a
  · linarith [h j hj,mul_nonpos_of_nonneg_of_nonpos pos a]
  · linarith [h i hi,mul_nonpos_of_nonpos_of_nonneg neg a]

/-- A strict mixture fixes the squared norm of the sum of the vectors in every optimizer. -/
theorem mixed_centroid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hL : 2 ≤ L) (valid : Valid L F) {p : Fin L → E} (hp : IsUnitFamily p)
    {i j : ℕ} (hi : i∈F) (hj : j∈F) (neg : delta L i < 0) (pos : 0 < delta L j)
    (h : Meets F (fun _ => 1) p L) : ‖∑ a, p a‖^2 = (L:ℝ) := by
  have bounds := average_bound hL valid hp h
  simp only [one_mul,line] at bounds
  have e : correlation p = 0 := by
    rcases lt_trichotomy (correlation p) 0 with t|t|t
    · linarith [bounds j hj,mul_neg_of_pos_of_neg pos t]
    · exact t
    · linarith [bounds i hi,mul_neg_of_neg_of_pos neg t]
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have n : (L:ℝ) * ((L:ℝ)-1) ≠ 0 := by nlinarith
  rw [correlation,div_eq_zero_iff] at e
  exact sub_eq_zero.mp (e.resolve_right n)

end JohnsonMix
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

variable {L : ℕ} {F : Finset ℕ} {w : ℕ → ℝ}

/-- Every optimal correlation is accounted for, including entire intervals
of ties. The two directions quantify over actual placements in Euclidean space. -/
theorem optimal_correlations (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    (w : ℕ → ℝ) (c : ℝ) :
    let z := weightedValue L F w hF
    let a := Affine.firstPoint F (intercept L w) (slope L w) (lower L) z
    let b := Affine.lastPoint F (intercept L w) (slope L w) z 1
    (∃ D : ℕ, ∃ p : Fin L → EuclideanSpace ℝ (Fin D),
      IsUnitFamily p ∧ correlation p = c ∧ Meets F w p z) ↔ c ∈ Set.Icc a b := by
  dsimp only
  rw [← (optimal_interval hL hF w).2 c]
  constructor
  · rintro ⟨D,p,hp,rfl,hm⟩
    exact ⟨correlation_mem hL hp,average_bound hL valid hp hm⟩
  · rintro ⟨hc,all⟩
    obtain ⟨p,hp,he⟩ := constant_levels hL hc
    refine ⟨L,p,hp,?_,?_⟩
    · have eq := he ∅
      simp [energy,sign,line,delta] at eq
      have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
      have nz : (L:ℝ)*((L:ℝ)-1) ≠ 0 := by nlinarith
      rw [correlation,div_eq_iff nz]
      linarith
    · intro S hs
      rw [he]
      exact all _ hs

private theorem unit_example (L : ℕ) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin L), IsUnitFamily p := by
  refine ⟨fun i => EuclideanSpace.single i 1,?_⟩
  intro i
  simp

/-- If no layers are requested, every lower bound is vacuously feasible. -/
theorem empty_layers (L : ℕ) (w : ℕ → ℝ) : guarantees L ∅ w = Set.univ := by
  ext z
  obtain ⟨p,hp⟩ := unit_example L
  simp only [Set.mem_univ,iff_true]
  exact ⟨L,p,hp,fun _ h => False.elim (by simp at h)⟩

private theorem tiny_energy (hL : L ≤ 1) {D : ℕ}
    {p : Fin L → EuclideanSpace ℝ (Fin D)} (hp : IsUnitFamily p)
    (S : Finset (Fin L)) : energy p S = L := by
  interval_cases L
  · simp [energy]
  · simp [energy,sign]
    split <;> norm_num <;> exact Or.inl (hp 0)

/-- For zero or one vector, each squared row score before weighting equals L. -/
theorem tiny_maximum (hL : L ≤ 1) (valid : Valid L F) (hF : F.Nonempty) (w : ℕ → ℝ) :
    IsGreatest (guarantees L F w) (F.inf' hF (fun s => w s * (L:ℝ))) := by
  constructor
  · obtain ⟨p,hp⟩ := unit_example L
    refine ⟨L,p,hp,?_⟩
    intro S hs
    rw [tiny_energy hL hp]
    exact Finset.inf'_le (fun s => w s * (L:ℝ)) hs
  · rintro z ⟨D,p,hp,hz⟩
    apply Finset.le_inf'
    intro s hs
    obtain ⟨S,mem⟩ := orbit_ne (valid s hs)
    have eq := mem_orbit.mp mem
    have t := hz S (by rwa [eq])
    rwa [tiny_energy hL hp,eq] at t

/-- A version with unsquared Euclidean lengths and multipliers on lengths. -/
def normGuarantees (L : ℕ) (F : Finset ℕ) (w : ℕ → ℝ) : Set ℝ :=
  {z | ∃ D : ℕ, ∃ p : Fin L → EuclideanSpace ℝ (Fin D),
    IsUnitFamily p ∧ ∀ S : Finset (Fin L), S.card ∈ F →
      z ≤ w S.card * ‖∑ i, sign S i • p i‖}

theorem length_of_squared (pos : ∀ i ∈ F, 0 ≤ w i) {a : ℝ}
    (h : IsGreatest (guarantees L F (fun i => w i ^ 2)) a) :
    IsGreatest (normGuarantees L F w) (Real.sqrt a) := by
  have pa : 0 ≤ a := by
    obtain ⟨p,hp⟩ := unit_example L
    exact h.2 ⟨L,p,hp,fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  constructor
  · obtain ⟨D,p,hp,guar⟩ := h.1
    refine ⟨D,p,hp,?_⟩
    intro S hs
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (pos _ hs) (norm_nonneg _))).mp
    rw [Real.sq_sqrt pa,mul_pow]
    exact guar S hs
  · rintro z ⟨D,p,hp,hz⟩
    rcases le_total z 0 with neg|nonneg
    · exact neg.trans (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ nonneg (Real.sqrt_nonneg a)).mp
    rw [Real.sq_sqrt pa]
    apply h.2
    refine ⟨D,p,hp,?_⟩
    intro S hs
    have t := pow_le_pow_left₀ nonneg (hz S hs) 2
    rw [mul_pow] at t
    exact t

theorem weighted_norm_maximum (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    (pos : ∀ i ∈ F, 0 ≤ w i) :
    IsGreatest (normGuarantees L F w)
      (Real.sqrt (weightedValue L F (fun i => w i ^ 2) hF)) :=
  length_of_squared pos (weighted_maximum hL valid hF _)

theorem unweighted_norm_maximum (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty) :
    IsGreatest (normGuarantees L F (fun _ => 1)) (Real.sqrt (value L F hF)) := by
  apply length_of_squared (fun _ _ => zero_le_one)
  simpa using unweighted_maximum hL valid hF

end JohnsonMix
end

#print axioms JohnsonMix.orbit_sum
#print axioms JohnsonMix.equicorrelated
#print axioms JohnsonMix.unweighted_maximum
#print axioms JohnsonMix.mixed_centroid
#print axioms JohnsonMix.weighted_maximum
#print axioms JohnsonMix.optimal_correlations
#print axioms JohnsonMix.weighted_norm_maximum
#print axioms JohnsonMix.unweighted_norm_maximum
#print axioms JohnsonMix.tiny_maximum
