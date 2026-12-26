import WidthLimit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extracting a signed projection by two families of disk tests

The normalized half-perimeter excess over a translated disk is the
angular mean of the positive part of the difference of support functions.
The identity below is in scalar form and also holds for arbitrary bounded
continuous functions on the circle. The derivation uses no limit in the
disk radius. Credit: @thesky1231 with OpenAI Codex assistance.
-/

open MeasureTheory OMA.S_mo_265431 WidthLimit
noncomputable section
namespace AngularProbe

def price (f a : ℝ → ℝ) (t : ℝ) :=
  ∫ x, max (f x - a x - t) 0 ∂angleLaw

theorem hinge {B y : ℝ} (hy : |y| ≤ B) :
    (∫ t in -B..B, max (y-t) 0) = (B+y)^2/2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  have hc : Continuous (fun t : ℝ => max (y-t) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have p : (∫ t in -B..y, max (y-t) 0) = ∫ t in -B..y, y-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h₁] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have q : (∫ t in y..B, max (y-t) 0) = ∫ _t in y..B, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h₂] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-B) y)
    (hc.intervalIntegrable y B),p,q,
    intervalIntegral.integral_sub (f := fun _ => y) (g := fun t => t) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem integrate_price (f a : ℝ → ℝ) (B : ℝ) (hf : Continuous f)
    (ha : Continuous a) (h : ∀ x, |f x - a x| ≤ B) :
    (∫ t in -B..B, price f a t) =
      ∫ x, (B + (f x-a x))^2/2 ∂angleLaw := by
  have hb := (abs_nonneg _).trans (h 0)
  let ν := volume.restrict (Set.Ioc (-B) B)
  have : IsFiniteMeasure ν := by
    change IsFiniteMeasure (volume.restrict (Set.Ioc (-B) B))
    exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable id ν := by
    have hi' : IntegrableOn (fun t : ℝ => t) (Set.Icc (-B) B) volume :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    exact hi'.mono_set Set.Ioc_subset_Icc_self
  have hi' : Integrable (fun p : ℝ × ℝ => max (f p.2 - a p.2 - p.1) 0)
      (ν.prod angleLaw) :=
    (((int_of_cont (hf.sub ha)).comp_snd ν).sub (hi.comp_fst angleLaw)).pos_part
  rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  unfold price
  rw [integral_integral_swap (f := fun t x => max (f x - a x - t) 0) hi']
  apply integral_congr_ae
  filter_upwards with x
  simpa only [intervalIntegral.integral_of_le (by linarith : -B ≤ B)] using hinge (h x)

theorem reconstruction {f a : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (ha : Continuous a) (ha0 : (∫ x, a x ∂angleLaw) = 0)
    (h : ∀ x, |f x| + |a x| ≤ B) :
    (∫ t in -B..B, price f (-a) t) - (∫ t in -B..B, price f a t) =
      2 * ∫ x, f x * a x ∂angleLaw := by
  have hn (x : ℝ) : |f x - (-a) x| ≤ B := by
    rw [Pi.neg_apply,sub_neg_eq_add]
    exact (abs_add_le _ _).trans (h x)
  have hp (x : ℝ) : |f x - a x| ≤ B := (abs_sub _ _).trans (h x)
  have i₁ : Integrable (fun x => (B + (f x-(-a) x))^2/2) angleLaw := int_of_cont (by fun_prop)
  have i₂ : Integrable (fun x => (B + (f x-a x))^2/2) angleLaw := int_of_cont (by fun_prop)
  rw [integrate_price _ _ _ hf ha.neg hn, integrate_price _ _ _ hf ha hp,
    ←integral_sub i₁ i₂]
  have aux (x : ℝ) :
      (B + (f x-(-a) x))^2/2 - (B + (f x-a x))^2/2 =
      2 * (f x*a x) + (2*B) * a x := by
    rw [Pi.neg_apply]
    ring
  simp_rw [aux]
  have ij : Integrable (fun x => f x * a x) angleLaw := int_of_cont (hf.mul ha)
  rw [integral_add (ij.const_mul _) ((int_of_cont ha).const_mul _),integral_const_mul,
    integral_const_mul,ha0,mul_zero,add_zero]

end AngularProbe
end

namespace AngularProbe
noncomputable section
def signed (f a : ℝ → ℝ) (B : ℝ) :=
  (∫ t in -B..B, price f (-a) t) - (∫ t in -B..B, price f a t)

theorem angular_coefficient {f : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ x, |f x|+1 ≤ B) :
    (2:ℝ) • (∫ x, f x • angle x ∂angleLaw) =
      (signed f Real.cos B : ℂ) + (signed f Real.sin B : ℂ) * Complex.I := by
  have hcos : (∫ x, Real.cos x ∂angleLaw) = 0 := by
    simpa only [Nat.cast_one,one_mul,add_zero] using mean_cos 1 (by decide) 0
  have hsin : (∫ x, Real.sin x ∂angleLaw) = 0 := by
    simpa only [Nat.cast_one,one_mul] using mean_sin 1 (by decide)
  have hi : Integrable (fun x => f x • angle x) angleLaw :=
    int_of_cont (hf.smul (Complex.continuous_ofReal.mul continuous_const).cexp)
  have r : (∫ x, f x • angle x ∂angleLaw).re = ∫ x, f x * Real.cos x ∂angleLaw := by
    change RCLike.re (∫ x, f x • angle x ∂angleLaw) = _
    rw [← integral_re hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (f x • angle x).re = _
    rw [Complex.smul_re,smul_eq_mul,angle,Complex.exp_ofReal_mul_I_re]
  have i : (∫ x, f x • angle x ∂angleLaw).im = ∫ x, f x * Real.sin x ∂angleLaw := by
    change RCLike.im (∫ x, f x • angle x ∂angleLaw) = _
    rw [← integral_im hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (f x • angle x).im = _
    rw [Complex.smul_im,smul_eq_mul,angle,Complex.exp_ofReal_mul_I_im]
  have cx (x : ℝ) : |f x| + |Real.cos x| ≤ B :=
    le_trans (add_le_add_right (Real.abs_cos_le_one x) _) (hB x)
  have sx (x : ℝ) : |f x| + |Real.sin x| ≤ B :=
    le_trans (add_le_add_right (Real.abs_sin_le_one x) _) (hB x)
  unfold signed
  rw [reconstruction hf Real.continuous_cos hcos cx, reconstruction hf Real.continuous_sin hsin sx]
  apply Complex.ext
  · rw [Complex.smul_re,r,smul_eq_mul]
    simp
  · rw [Complex.smul_im,i,smul_eq_mul]
    simp

end
end AngularProbe
