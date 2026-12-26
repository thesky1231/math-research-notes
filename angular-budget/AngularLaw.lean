import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
/-!
The probability measure and its instance are taken from @deepqntm's
statement of MO 265431 in the Left to Solve project, Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/blob/578313ee4ff3d27d4bc5b0a285e03e52a904bd66/statements/mo-265431.lean
Only the angular definitions needed in this directory are retained.
-/
namespace OMA.S_mo_265431

open MeasureTheory
open scoped ENNReal

noncomputable def angleLaw : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ico 0 (2 * Real.pi))

instance : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have h : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ h, ENNReal.ofReal_one]

end OMA.S_mo_265431
