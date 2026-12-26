import AngularLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

/-!
# Necessary harmonic tests for the budget in MO 265431

Formalized by @thesky1231 with OpenAI Codex assistance.
The statement uses the angular probability measure and the drift condition
from OMA.R_mo_265431_R1_H4_R2.H1. No choice of price depending only
on directional widths can meet that condition, even on smooth inputs.
-/

open MeasureTheory Filter Topology OMA.S_mo_265431
open scoped ENNReal
noncomputable section
namespace WidthLimit

def wave (m : ℕ) (x : ℝ) := Real.cos (m * x)
def angle (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
def inc (f : ℝ → ℝ) (θ x : ℝ) := max (f x) (f (x-θ)) - f x
def cost (f : ℝ → ℝ) (θ : ℝ) := ∫ x, inc f θ x ∂angleLaw
def next (f : ℝ → ℝ) (θ x : ℝ) :=
  let g := fun y : ℝ => max (f y) (f (y-θ))
  let a := (2:ℝ) • (∫ y, g y • angle y ∂angleLaw)
  g x - (a * star (angle x)).re

def drift (V : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
    (∫ x, f x • angle x ∂angleLaw) = 0 →
    (∫⁻ θ, ENNReal.ofReal (V (next f θ) + 4 * cost f θ) ∂angleLaw) ≤
      ENNReal.ofReal (V f)

theorem int_of_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f angleLaw := by
  have hi : IntegrableOn f (Set.Icc 0 (2*Real.pi)) volume :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn f (Set.Ico 0 (2*Real.pi)) volume := hi.mono_set Set.Ico_subset_Icc_self
  exact Integrable.smul_measure hj ENNReal.ofReal_ne_top

theorem wave_cont (m : ℕ) : Continuous (wave m) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
theorem wave_per (m : ℕ) : Function.Periodic (wave m) (2*Real.pi) := by
  intro x
  unfold wave
  rw [mul_add,Real.cos_add_nat_mul_two_pi]

theorem mean_cos (m : ℕ) (hm : 0 < m) (a : ℝ) :
    (∫ x : ℝ, Real.cos (m*x+a) ∂angleLaw) = 0 := by
  have h : (m:ℝ) ≠ 0 := by positivity
  rw [angleLaw,integral_smul_measure,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos (t+a)) h,
    intervalIntegral.integral_comp_add_right Real.cos a, integral_cos,
    mul_zero, zero_add, add_comm _ a,Real.sin_add_nat_mul_two_pi, sub_self, smul_zero, smul_zero]

theorem mean_sin (m : ℕ) (hm : 0 < m) :
    (∫ x : ℝ, Real.sin (m*x) ∂angleLaw) = 0 := by
  have h : (m:ℝ) ≠ 0 := by positivity
  rw [angleLaw,integral_smul_measure,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [intervalIntegral.integral_comp_mul_left Real.sin h,integral_sin,
    mul_zero,show (m:ℝ)*(2*Real.pi) = 0 + (m:ℝ)*(2*Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi,sub_self,smul_zero,smul_zero]

theorem mean_wave (m : ℕ) (hm : 0 < m) : (∫ x, wave m x ∂angleLaw) = 0 := by
  simpa only [wave,add_zero] using mean_cos m hm 0

theorem wave_centered (m : ℕ) (hm : 2 ≤ m) :
    (∫ x, wave m x • angle x ∂angleLaw) = 0 := by
  have hi : Integrable (fun x => wave m x • angle x) angleLaw :=
    int_of_cont ((wave_cont m).smul (Complex.continuous_ofReal.mul continuous_const).cexp)
  have lt : 1 ≤ m := by omega
  apply Complex.ext
  · change RCLike.re (∫ x, wave m x • angle x ∂angleLaw) = (0:ℝ)
    rw [← integral_re hi]
    have e (x : ℝ) : RCLike.re (wave m x • angle x) =
        (wave (m+1) x + wave (m-1) x)/2 := by
      change (wave m x • angle x).re = _
      rw [Complex.smul_re,smul_eq_mul]
      unfold angle wave
      rw [Complex.exp_ofReal_mul_I_re,Nat.cast_add,Nat.cast_sub lt,Nat.cast_one,
          add_mul,sub_mul,one_mul,Real.cos_add,Real.cos_sub]
      ring
    simp_rw [e]
    rw [integral_div,integral_add (int_of_cont (wave_cont _)) (int_of_cont (wave_cont _)),
      mean_wave _ (by omega),mean_wave _ (by omega),add_zero,zero_div]
  · change RCLike.im (∫ x, wave m x • angle x ∂angleLaw) = (0:ℝ)
    rw [← integral_im hi]
    have e (x : ℝ) : RCLike.im (wave m x • angle x) =
        (Real.sin ((m+1:ℕ)*x) - Real.sin ((m-1:ℕ)*x))/2 := by
      change (wave m x • angle x).im = _
      rw [Complex.smul_im,smul_eq_mul]
      unfold angle wave
      rw [Complex.exp_ofReal_mul_I_im,Nat.cast_add,Nat.cast_sub lt,Nat.cast_one,
          add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
      ring
    simp_rw [e]
    have hsin (j : ℕ) : Integrable (fun x : ℝ => Real.sin (j*x)) angleLaw :=
      int_of_cont (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [integral_div,integral_sub (hsin _) (hsin _),mean_sin _ (by omega),
      mean_sin _ (by omega),sub_zero,zero_div]


theorem product_mean (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    (∫ x, wave m x * wave m (x-θ) ∂angleLaw) = wave m θ / 2 := by
  have ht (x : ℝ) : wave m x * wave m (x-θ) =
      (Real.cos ((2*m:ℕ)*x + (-(m:ℝ)*θ)) + wave m θ)/2 := by
    unfold wave
    rw [show ((2*m:ℕ):ℝ)*x + (-(m:ℝ)*θ) = (m:ℝ)*x + m*(x-θ) by push_cast;ring,
      show (m:ℝ)*θ = (m:ℝ)*x - m*(x-θ) by ring, Real.cos_add,Real.cos_sub]
    ring
  simp_rw [ht]
  have hi : Integrable (fun x : ℝ => Real.cos ((2*m:ℕ)*x + (-(m:ℝ)*θ))) angleLaw :=
    int_of_cont (by fun_prop)
  rw [integral_div,integral_add hi (integrable_const _),mean_cos _ (by omega),
    integral_const,probReal_univ,one_smul,zero_add]

theorem cost_lower (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    1 - wave m θ ≤ 4 * cost (wave m) θ := by
  let f := wave m
  let g := fun x => wave m (x-θ)
  have hf : Continuous f := wave_cont _
  have hg : Continuous g := hf.comp (continuous_id.sub continuous_const)
  have hfg : (∫ x, f x * g x ∂angleLaw) = f θ / 2 := product_mean m hm θ
  have hff : (∫ x, f x * f x ∂angleLaw) = 1/2 := by
    simpa only [f, wave, sub_zero, mul_zero, Real.cos_zero] using product_mean m hm 0
  have hf' : (∫ x, f x ∂angleLaw) = 0 := mean_wave m hm
  have hg' : (∫ x, g x ∂angleLaw) = 0 := by
    simpa only [g, wave,mul_add,mul_neg,neg_mul,sub_eq_add_neg] using mean_cos m hm (-(m:ℝ)*θ)
  let lower := fun x => (g x - f x - (f x*g x-f x*f x))/2
  have he : (∫ x, lower x ∂angleLaw) = (1 - f θ)/4 := by
    unfold lower
    rw [integral_div,integral_sub (f := fun x => g x - f x) (g := fun x => f x*g x-f x*f x)
      (int_of_cont (hg.sub hf))
      (int_of_cont ((hf.mul hg).sub (hf.mul hf))),
      integral_sub (int_of_cont hg) (int_of_cont hf),
      integral_sub (f := fun x => f x*g x) (g := fun x => f x*f x)
        (int_of_cont (hf.mul hg)) (int_of_cont (hf.mul hf)),hf',hg',hfg,hff]
    ring
  have hle : lower ≤ inc f θ := by
    intro x
    change (g x - f x - (f x*g x-f x*f x))/2 ≤ max (f x) (g x)-f x
    have h1 : -1 ≤ f x := Real.neg_one_le_cos _
    have h2 : f x ≤ 1 := Real.cos_le_one _
    rcases le_total (f x) (g x) with h|h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+f x by linarith)]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)]
  have hl : Continuous lower :=
    ((hg.sub hf).sub ((hf.mul hg).sub (hf.mul hf))).div_const _
  have h := integral_mono (int_of_cont hl) (int_of_cont ((hf.max hg).sub hf)) hle
  rw [he] at h
  simp only [Pi.sub_apply] at h
  change 1 - f θ ≤ 4 * ∫ x, max (f x) (g x)- f x ∂angleLaw
  linarith

theorem wave_charge {V : (ℝ → ℝ) → ℝ} (hn : ∀ f, 0 ≤ V f) (hd : drift V)
    {m : ℕ} (hm : 2 ≤ m) : 1 ≤ V (wave m) := by
  have hm' : 0 < m := by omega
  have hi : Integrable (fun x => 1 - wave m x) angleLaw :=
    (integrable_const _).sub (int_of_cont (wave_cont _))
  have hp : ∀ x, 0 ≤ 1 - wave m x := fun x => sub_nonneg.mpr (Real.cos_le_one _)
  have he : (∫⁻ x, ENNReal.ofReal (1-wave m x) ∂angleLaw) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
      integral_sub (integrable_const _) (int_of_cont (wave_cont _)),
      integral_const, probReal_univ,one_smul,mean_wave m hm',sub_zero,ENNReal.ofReal_one]
  apply ENNReal.one_le_ofReal.mp
  rw [← he]
  refine le_trans (lintegral_mono ?_) (hd _ (wave_cont m) (wave_per m) (wave_centered m hm))
  intro θ
  exact ENNReal.ofReal_le_ofReal ((cost_lower m hm' θ).trans (le_add_of_nonneg_left (hn _)))

theorem no_width_price {V : (ℝ → ℝ) → ℝ} (h0 : V (fun _ => 0) = 0)
    (hn : ∀ f, 0 ≤ V f) (hd : drift V)
    (hw : ∀ f g : ℝ → ℝ, (∀ x, f x + f (x+Real.pi) = g x + g (x+Real.pi)) → V f = V g) :
    False := by
  have hx : V (wave 3) = V (fun _ => 0) := by
    apply hw
    intro x
    unfold wave
    norm_num
    rw [show (3:ℝ)*(x+Real.pi) = 3*x+Real.pi+2*Real.pi by ring,
      Real.cos_add_two_pi,Real.cos_add_pi,add_neg_cancel]
  linarith [wave_charge hn hd (m:=3) (by decide)]

end WidthLimit
end
