import Mathlib

/-!
# Rank tests for the balanced-layer Gram matrix

The diagonal is one. Off the diagonal the entry in positions i,j is
1 − (b i + b j)/2. All statements below concern real matrices, with no
assumption on how b was produced by an optimization problem.
-/

noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix
open scoped Matrix

variable {L : ℕ} {b : Fin L → ℝ}

def gram (b : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of (fun i j => if i=j then 1 else 1-(b i+b j)/2)

theorem hermitian (b : Fin L → ℝ) : (gram b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [gram,Matrix.of_apply,star_trivial]
  by_cases eq : i=j
  · subst j
    rfl
  · rw [if_neg eq,if_neg (Ne.symm eq),add_comm (b i)]

theorem row (b x : Fin L → ℝ) (i : Fin L) :
    (gram b *ᵥ x) i = b i*x i + (1-b i/2)*(∑ j,x j) - (∑ j,b j*x j)/2 := by
  have term (j : Fin L) : gram b i j * x j =
      (if i=j then b i*x i else 0) + (1-b i/2)*x j - (b j*x j)/2 := by
    simp only [gram,Matrix.of_apply]
    by_cases h : i=j
    · subst j; simp only [if_true]; ring
    · simp only [if_neg h]; ring
  simp only [Matrix.mulVec,dotProduct,term,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    ← Finset.mul_sum,← Finset.sum_div]

theorem quadratic (b x : Fin L → ℝ) :
    star x ⬝ᵥ (gram b *ᵥ x) =
      (∑ i,b i*(x i)^2) + (∑ i,x i)^2 - (∑ i,x i)*(∑ i,b i*x i) := by
  have term (i : Fin L) : x i * (gram b *ᵥ x) i =
      b i*(x i)^2 + x i*(∑ j,x j) - (b i*x i)*((∑ j,x j)/2)
      - x i*((∑ j,b j*x j)/2) := by rw [row]; ring
  simp only [star_trivial,dotProduct,term,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul]
  ring

/-- The squared score of an arbitrary sign row is affine in b. -/
theorem sign_score (b u : Fin L → ℝ) (hu : ∀ i, u i * u i = 1) :
    star u ⬝ᵥ (gram b *ᵥ u) =
      (∑ i,b i) + (∑ i,u i)^2 - (∑ i,u i)*(∑ i,b i*u i) := by
  rw [quadratic]
  simp only [sq,hu,mul_one]

private theorem zero_sum_kernel (hL : 2 < L)
    (sparse : ∀ i j, b i = 0 → b j = 0 → i=j)
    {x : Fin L → ℝ} (kernel : gram b *ᵥ x = 0) (sum : (∑ i,x i)=0) :
    x=0 := by
  let t := ∑ i,b i*x i
  have point (i : Fin L) : b i*x i = t/2 := by
    have h := congrFun kernel i
    rw [row,sum,mul_zero,add_zero,Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  have tsum : t=(L:ℝ)*(t/2) := by
    calc
      t = ∑ _i : Fin L,t/2 := Finset.sum_congr rfl (fun i _ => point i)
      _ = _ := by simp
  have hl : (2:ℝ) < L := by exact_mod_cast hL
  have zero : t = 0 := by
    have pair : ((L:ℝ)-2)*t = 0 := by linarith
    exact (mul_eq_zero.mp pair).resolve_left (by linarith)
  have vanish (i : Fin L) (hi : b i ≠ 0) : x i=0 := by
    apply (mul_eq_zero.mp (show b i*x i=0 by rw [point,zero,zero_div])).resolve_left hi
  ext i
  by_cases hi : b i=0
  · have h : (∑ j,x j)=x i := by
      rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
      intro j _ ne
      exact vanish j (fun hj => ne (sparse _ _ hj hi))
    exact h.symm.trans sum
  · exact vanish i hi

/-- With at most one zero coordinate the kernel has dimension at most one.
Positive semidefiniteness is not needed. -/
theorem rank_lower (hL : 2 < L) (sparse : ∀ i j, b i = 0 → b j = 0 → i=j) :
    L-1 ≤ (gram b).rank := by
  let K := LinearMap.ker (gram b).mulVecLin
  let s : K →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x.val i
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro a x; simp [Finset.mul_sum] }
  have inj : Function.Injective s := by
    intro x y e
    have k : gram b *ᵥ (x.val-y.val) = 0 := (x-y : K).property
    have eq : (∑ i,(x.val-y.val) i) = 0 := by
      simp only [Pi.sub_apply,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr e
    exact Subtype.ext (sub_eq_zero.mp (zero_sum_kernel hL sparse k eq))
  have dim : Module.finrank ℝ K ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have rank := (gram b).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at rank
  change (gram b).rank + Module.finrank ℝ K = L at rank
  omega

end JohnsonMix.Balanced
end

noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix
open scoped Matrix

variable {L : ℕ} {b : Fin L → ℝ} {z : Fin L}

/-- In coordinates indexed by i ≠ z take x_i − (sum x)/2.
Use the sum itself for coordinate z. -/
def basisChange (z : Fin L) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of (fun i j => if i=z then 1 else (if i=j then 1 else 0)-1/2)

theorem basisChange_unit (z : Fin L) : IsUnit (basisChange z) := by
  have pivot (x : Fin L → ℝ) : (basisChange z *ᵥ x) z = ∑ i,x i := by
    simp [basisChange,Matrix.mulVec,dotProduct]
  have other (x : Fin L → ℝ) (i : Fin L) (ne : i ≠ z) :
      (basisChange z *ᵥ x) i = x i - (1/2)*∑ j,x j := by
    simp [basisChange,Matrix.mulVec,dotProduct,ne,sub_mul,ite_mul,
      Finset.sum_sub_distrib,← Finset.mul_sum]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have sums := congrFun e z
  rw [pivot,pivot] at sums
  have outside (i : Fin L) (ne : i ≠ z) : x i = y i := by
    have eq := congrFun e i
    rw [other x i ne,other y i ne,sums] at eq
    linarith
  ext i
  by_cases eq : i=z
  · subst i
    have seen : (∑ i∈univ.erase z,x i) = ∑ i∈univ.erase z,y i :=
      Finset.sum_congr rfl (fun i hi => outside i (mem_erase.mp hi).1)
    rw [← Finset.sum_erase_add _ x (mem_univ z),← Finset.sum_erase_add _ y (mem_univ z),
        seen] at sums
    exact add_left_cancel sums
  · exact outside i eq

def pivots (b : Fin L → ℝ) (z : Fin L) (i : Fin L) : ℝ :=
  if i=z then 1-(∑ j,b j)/4 else b i

/-- Explicit congruence diagonalization if at least one b_i vanishes. -/
theorem diagonalization (hz : b z = 0) :
    gram b = star (basisChange z) * diagonal (pivots b z) * basisChange z := by
  ext i j
  have term (k : Fin L) :
      (star (basisChange z) * diagonal (pivots b z)) i k * basisChange z k j =
      (if k=z then 1-(∑ a,b a)/4 else 0) +
      (if k=i then (if i=j then b i else 0) else 0) -
      (if k=i then b i/2 else 0) - (if k=j then b j/2 else 0) + b k/4 := by
    rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      star_trivial]
    simp only [basisChange,Matrix.of_apply,pivots]
    by_cases ki : k=i <;> by_cases kj : k=j
    · subst i; subst j
      by_cases h : k=z
      · subst k; simp [hz]
      · simp only [if_true,if_neg h]; ring
    · subst i
      by_cases h : k=z
      · subst k; simp [hz,kj]
      · simp only [if_true,if_neg h,if_neg kj]; ring
    · subst j
      by_cases h : k=z
      · subst k; simp [hz,ki]
      · simp only [if_true,if_neg h,if_neg ki]; ring
    · by_cases h : k=z
      · subst k; simp [hz,ki,kj]
      · simp only [if_neg h,if_neg ki,if_neg kj]; ring
  rw [Matrix.mul_apply]
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',mem_univ,if_true,← Finset.sum_div,gram,Matrix.of_apply]
  by_cases eq : i=j
  · subst i; simp only [if_true]; ring
  · rw [if_neg eq,if_neg eq]; ring

/-- The PSD criterion also includes the boundary sum b = 4. -/
theorem psd_iff (hz : b z = 0) :
    (gram b).PosSemidef ↔ (∀ i, 0 ≤ b i) ∧ (∑ i,b i) ≤ 4 := by
  rw [diagonalization hz,Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (basisChange_unit z),Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h
    constructor
    · intro i
      by_cases hi : i=z
      · rw [hi,hz]
      · simpa [pivots,hi] using h i
    · have t := h z
      simp [pivots] at t
      linarith
  · rintro ⟨nonneg,bound⟩ i
    unfold pivots
    split
    · linarith
    · exact nonneg i

/-- Rank with a zero coordinate. This includes every possible number
of zero coordinates and does not require positive semidefiniteness. -/
theorem rank_pivots (hz : b z = 0) :
    (gram b).rank = (univ.filter (fun i => b i ≠ 0)).card +
      if (∑ i,b i) = 4 then 0 else 1 := by
  have u := basisChange_unit z
  have v : IsUnit (star (basisChange z)) := by
    rw [Matrix.star_eq_conjTranspose,Matrix.isUnit_conjTranspose]; exact u
  rw [diagonalization hz,Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp v),
    Matrix.rank_diagonal,Fintype.card_subtype]
  by_cases eq : (∑ i,b i)=4
  · rw [if_pos eq,add_zero]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,mem_univ,true_and]
    by_cases h : i=z
    · subst i; norm_num [pivots,eq,hz]
    · simp [pivots,h]
  · have e : (1:ℝ)-(∑ i,b i)/4 ≠ 0 := by intro no; apply eq; linarith
    have update : (univ.filter (fun i => pivots b z i ≠ 0)) =
        insert z (univ.filter (fun i => b i ≠ 0)) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_filter,mem_univ,true_and]
      by_cases h : i=z
      · subst i; simp [pivots,e]
      · simp [pivots,h]
    rw [if_neg eq,update,Finset.card_insert_of_notMem (by simp [hz])]

theorem rank_at_zero (hz : b z = 0) (psd : (gram b).PosSemidef) :
    (gram b).rank = (univ.filter (fun i => 0 < b i)).card +
      if (∑ i,b i) < 4 then 1 else 0 := by
  obtain ⟨pos,le⟩ := (psd_iff hz).mp psd
  have e : (univ.filter (fun i => b i ≠ 0)) = univ.filter (fun i => 0 < b i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ne_comm.trans (lt_iff_le_and_ne.trans
      (and_iff_right (pos i))).symm
  rw [rank_pivots hz,e]
  rcases le.eq_or_lt with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.ge)]
  · rw [if_neg h.ne,if_pos h]

end JohnsonMix.Balanced
end
noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix
open scoped Matrix

variable {L : ℕ} {b : Fin L → ℝ}

theorem pair_bounds (h : (gram b).PosSemidef) {i j : Fin L} (ne : i ≠ j) :
    0 ≤ b i+b j ∧ b i+b j ≤ 4 := by
  have u := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have v := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,
    Matrix.mulVec_single_one,add_dotProduct,sub_dotProduct,single_dotProduct,
    Pi.add_apply,Pi.sub_apply,Matrix.col_apply,gram,Matrix.of_apply,
    if_true,if_neg ne,if_neg ne.symm] at u v
  constructor <;> linarith

/-- These pair inequalities alone already bound the search region. -/
theorem coordinate_bounds (hL : 2 < L)
    (pairs : ∀ i j, i ≠ j → 0 ≤ b i+b j ∧ b i+b j ≤ 4) (i : Fin L) :
    -2 ≤ b i ∧ b i ≤ 4 := by
  let a : Fin L := ⟨0,by omega⟩
  let c : Fin L := ⟨1,by omega⟩
  let d : Fin L := ⟨2,by omega⟩
  have ac : a ≠ c := by simp [a,c]
  have ad : a ≠ d := by simp [a,d]
  have cd : c ≠ d := by simp [c,d]
  obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    by_cases ia : i=a
    · exact ⟨c,d,ia ▸ ac,ia ▸ ad,cd⟩
    by_cases ic : i=c
    · exact ⟨a,d,ia,ic ▸ cd,ad⟩
    exact ⟨a,c,ia,ic,ac⟩
  constructor <;> linarith [pairs _ _ ij,pairs _ _ ik,pairs _ _ jk]

def quad (b x : Fin L → ℝ) := star x ⬝ᵥ (gram b *ᵥ x)

theorem quad_mix (b c x : Fin L → ℝ) {u v : ℝ} (huv : u+v=1) :
    quad (u • b + v • c) x = u*quad b x+v*quad c x := by
  unfold quad
  simp only [quadratic,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination -(∑ i,x i)^2 * huv

theorem quad_scale (b x : Fin L → ℝ) (t : ℝ) :
    quad b (t • x) = t^2 * quad b x := by
  unfold quad
  rw [quadratic,quadratic]
  have e (i : Fin L) : b i*((t • x) i)^2 = t^2*(b i*(x i)^2) := by
    simp only [Pi.smul_apply,smul_eq_mul]; ring
  have f (i : Fin L) : b i*(t • x) i = t*(b i*x i) := by
    simp only [Pi.smul_apply,smul_eq_mul]; ring
  simp_rw [e,f]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

/-- Strict positivity of the equicorrelated point in the interior. -/
theorem uniform_positive {c : ℝ} (hi : c < 1) (lo : 0 < 1+((L:ℝ)-1)*c) :
    (gram (fun _ : Fin L => 1-c)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hermitian _,?_⟩
  intro x hx
  have q : 0 < ∑ i,x i ^ 2 := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩
  have cauchy : (∑ i,x i)^2 ≤ (L:ℝ)*∑ i,x i^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  rw [quadratic]
  simp only [← Finset.mul_sum]
  rcases le_total 0 c with h|h
  · linarith [mul_nonneg h (sq_nonneg (∑ i,x i)),mul_pos (sub_pos.mpr hi) q]
  · linarith [mul_le_mul_of_nonpos_left cauchy h,mul_pos lo q]

theorem pd_convex (L : ℕ) : Convex ℝ {b : Fin L → ℝ | (gram b).PosDef} := by
  intro b hb c hc u v hu hv total
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hermitian _,?_⟩
  intro x hx
  have p : 0 < quad b x := (Matrix.posDef_iff_dotProduct_mulVec.mp hb).2 hx
  have q : 0 < quad c x := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hx
  change 0 < quad _ _
  rw [quad_mix _ _ _ total]
  rcases hu.eq_or_lt with e|p'
  · subst u
    rw [zero_add] at total
    rwa [total,zero_mul,zero_add,one_mul]
  · exact add_pos_of_pos_of_nonneg (mul_pos p' p) (mul_nonneg hv q.le)

end JohnsonMix.Balanced
end
noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix

variable {L : ℕ} {a b : Fin L → ℝ}

private theorem unit_sphere {x : Fin L → ℝ} (h : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin L → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem sphere_ne {x : Fin L → ℝ} (h : x ∈ Metric.sphere (0 : Fin L → ℝ) 1) :
    x ≠ 0 := by
  intro e
  rw [mem_sphere_zero_iff_norm,e,norm_zero] at h
  norm_num at h

private theorem continuous_quad (b : Fin L → ℝ) : Continuous (quad b) := by
  have e : quad b = fun x : Fin L → ℝ =>
      (∑ i,b i*(x i)^2) + (∑ i,x i)^2 - (∑ i,x i)*(∑ i,b i*x i) :=
    funext (fun x => quadratic b x)
  rw [e]
  fun_prop

theorem psd_full_iff (h : (gram b).PosSemidef) :
    (gram b).rank = L ↔ (gram b).PosDef := by
  rw [h.posDef_iff_isUnit]
  constructor
  · intro eq
    have m := (gram b).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at m
    change (gram b).rank + Module.finrank ℝ (LinearMap.ker (gram b).mulVecLin) = L at m
    have z : Module.finrank ℝ (LinearMap.ker (gram b).mulVecLin) = 0 := by omega
    have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
    exact Matrix.mulVec_injective_iff_isUnit.mp inj
  · intro u
    simpa using Matrix.rank_of_isUnit (gram b) u

/-- Moving from a positive definite point to any non-positive-definite
point meets a singular positive semidefinite matrix. The least quotient
on a unit sphere produces the interpolation parameter. -/
theorem singular_segment (start : (gram a).PosDef) (stop : ¬ (gram b).PosDef) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      (gram (u • a + v • b)).PosSemidef ∧ (gram (u • a + v • b)).rank < L := by
  have pos (x : Fin L → ℝ) (h : x ≠ 0) : 0 < quad a x :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp start).2 h
  obtain ⟨x,nx,loss⟩ : ∃ x : Fin L → ℝ, x ≠ 0 ∧ quad b x ≤ 0 := by
    by_contra! h
    exact stop (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hermitian b,fun y hy => h y hy⟩)
  let S := Metric.sphere (0 : Fin L → ℝ) 1
  have cs : IsCompact S := isCompact_sphere _ _
  have cont : ContinuousOn (quad b / quad a) S :=
    (continuous_quad b).continuousOn.div (continuous_quad a).continuousOn
      (fun y hy => (pos y (sphere_ne hy)).ne')
  obtain ⟨y,mem,least⟩ := cs.exists_isMinOn ⟨_,unit_sphere nx⟩ cont
  have ny := sphere_ne mem
  let t := quad b y / quad a y
  have exactAt : t*quad a y = quad b y := div_mul_cancel₀ _ (pos _ ny).ne'
  have bound (z : Fin L → ℝ) : t*quad a z ≤ quad b z := by
    by_cases zero : z=0
    · subst z
      simp [quad]
    have le : t ≤ quad b (‖z‖⁻¹ • z) / quad a (‖z‖⁻¹ • z) := least (unit_sphere zero)
    have h := (le_div_iff₀ (pos _ (sphere_ne (unit_sphere zero)))).mp le
    rw [quad_scale,quad_scale,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have neg : t ≤ 0 := by
    have le := (bound x).trans loss
    exact le_of_mul_le_mul_right (by simpa using le : t*quad a x ≤ 0*quad a x) (pos x nx)
  let v := 1/(1-t)
  let u := -t*v
  have pv : 0 < v := by unfold v; exact div_pos one_pos (by linarith)
  have pu : 0 ≤ u := mul_nonneg (neg_nonneg.mpr neg) pv.le
  have sum : u+v=1 := by
    have h : (1-t)*v=1 := mul_div_cancel₀ _ (by linarith)
    unfold u
    linarith
  have e (z : Fin L → ℝ) :
      quad (u • a + v • b) z = v*(quad b z-t*quad a z) := by
    rw [quad_mix _ _ _ sum]
    unfold u
    ring
  have ps : (gram (u • a + v • b)).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hermitian _,fun z => ?_⟩
    change 0 ≤ quad _ _
    rw [e]
    exact mul_nonneg pv.le (sub_nonneg.mpr (bound z))
  refine ⟨u,v,pu,pv.le,sum,ps,?_⟩
  have le : (gram (u • a + v • b)).rank ≤ L := by
    simpa using Matrix.rank_le_card_width (gram (u • a + v • b))
  apply lt_of_le_of_ne le
  intro equal
  have good := (psd_full_iff ps).mp equal
  have contradiction : 0 < quad (u • a + v • b) y :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp good).2 ny
  rw [e,exactAt,sub_self,mul_zero] at contradiction
  exact lt_irrefl _ contradiction

/-- Any generating set of the polytope suffices for the definiteness test.
The generators need not be positive semidefinite. -/
theorem singular_iff_bad_generator {V : Set (Fin L → ℝ)}
    (contains : a ∈ convexHull ℝ V) (start : (gram a).PosDef) :
    (∃ b ∈ convexHull ℝ V, (gram b).PosSemidef ∧ (gram b).rank < L) ↔
      ∃ b ∈ V, ¬ (gram b).PosDef := by
  constructor
  · rintro ⟨b,hb,ps,lt⟩
    by_contra! all
    have sub : V ⊆ {w | (gram w).PosDef} := fun v hv => all v hv
    have h := convexHull_min sub (pd_convex L) hb
    exact lt.ne ((psd_full_iff ps).mpr h)
  · rintro ⟨b,hb,bad⟩
    obtain ⟨u,v,pu,pv,sum,ps,rk⟩ := singular_segment start bad
    exact ⟨_,(convex_convexHull ℝ V) contains (subset_convexHull ℝ V hb) pu pv sum,ps,rk⟩

/-- Ranks strictly below L−1 are determined entirely by possible supports
in the nonnegative part of the feasible set. -/
theorem low_rank_iff (hL : 2 < L) (P : Set (Fin L → ℝ)) {d : ℕ} (small : d < L-1) :
    (∃ b ∈ P, (gram b).PosSemidef ∧ (gram b).rank ≤ d) ↔
    ∃ b ∈ P, (∀ i, 0 ≤ b i) ∧ (∑ i,b i) ≤ 4 ∧
      (univ.filter (fun i => 0 < b i)).card +
        (if (∑ i,b i)<4 then 1 else 0) ≤ d := by
  constructor
  · rintro ⟨b,hb,ps,rk⟩
    obtain ⟨z,hz⟩ : ∃ z, b z=0 := by
      by_contra! none
      have low := rank_lower (b:=b) hL (fun i _ e => False.elim (none i e))
      omega
    obtain ⟨pos,bd⟩ := (psd_iff hz).mp ps
    rw [rank_at_zero hz ps] at rk
    exact ⟨b,hb,pos,bd,rk⟩
  · rintro ⟨b,hb,pos,bd,rk⟩
    obtain ⟨z,hz⟩ : ∃ z, b z=0 := by
      by_contra! none
      have all (i : Fin L) : 0 < b i := lt_of_le_of_ne (pos i) (Ne.symm (none i))
      have card : (univ.filter (fun i => 0 < b i)).card = L := by simp [all]
      omega
    have ps := (psd_iff hz).mpr ⟨pos,bd⟩
    exact ⟨b,hb,ps,by rwa [rank_at_zero hz ps]⟩

end JohnsonMix.Balanced
end

#print axioms JohnsonMix.Balanced.rank_lower
#print axioms JohnsonMix.Balanced.rank_at_zero
#print axioms JohnsonMix.Balanced.psd_iff
#print axioms JohnsonMix.Balanced.uniform_positive
#print axioms JohnsonMix.Balanced.singular_iff_bad_generator
#print axioms JohnsonMix.Balanced.low_rank_iff
