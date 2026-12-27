import FibRankProduct
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Fractional parameters at roots of positive Fibonomial polynomials

The Fibonacci rank hypotheses are stated in terms of the usual
integer Fibonacci sequence.  We reconstruct the primitive root
over an algebraically closed field.
-/

namespace FibRoot.Rank

open Polynomial

variable {K : Type*} [Field K] {a b c x : K} {h e : ℕ}

lemma binet_difference (ha : a+b=1) (hb : a*b = -1) (j : ℕ) :
    a^j - b^j = (a-b)*(F j : K) := by
  have ha' : a^2=a+1 := by linear_combination a*ha-hb
  have hb' : b^2=b+1 := by linear_combination b*ha-hb
  have h₁ := power_fibonacci ha' j
  have h₂ := power_fibonacci hb' j
  rw [pow_succ] at h₁ h₂
  linear_combination -b*h₁+a*h₂+(a^j-b^j)*hb

lemma binet_order (ha : a+b=1) (hb : a*b = -1) (hne : a ≠ b) (j : ℕ) :
    (-a^2)^j = 1 ↔ (F j : K) = 0 := by
  have hne' : b ≠ 0 := by intro h;rw [h,mul_zero] at hb; exact neg_ne_zero.mpr one_ne_zero hb.symm
  have h : -a^2 * b = a := by linear_combination -a*hb
  rw [← mul_left_inj' (pow_ne_zero j hne'),← mul_pow,h,one_mul,← sub_eq_zero,
    binet_difference ha hb,mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hne)

lemma binet_pair [IsAlgClosed K] (h₂ : (2 : K) ≠ 0) (h₅ : (5 : K) ≠ 0) :
    ∃ a b : K, a+b=1 ∧ a*b= -1 ∧ a ≠ b := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (show 0 < 2 by decide)
  refine ⟨(1+s)/2,(1-s)/2,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -hs
  intro hh
  have he := (div_left_inj' h₂).mp hh
  have hn : s=0 := (mul_eq_zero.mp (show (2:K)*s=0 by linear_combination he)).resolve_left h₂
  rw [hn,zero_pow (by decide : 2 ≠ 0)] at hs
  exact h₅ hs.symm

lemma rank_binet [IsAlgClosed K] (h₂ : (2 : K) ≠ 0) (h₅ : (5 : K) ≠ 0)
    (ho : Odd h) (hz : (F h : K) = 0)
    (hr : ∀ j : ℕ, 0 < j → j < h → (F j : K) ≠ 0) :
    ∃ a b : K, a+b=1 ∧ a*b= -1 ∧ IsPrimitiveRoot (-a^2) h ∧ a^h=b^h := by
  obtain ⟨a,b,ha,hb,hne⟩ := binet_pair h₂ h₅
  refine ⟨a,b,ha,hb,IsPrimitiveRoot.mk_of_lt _ ho.pos ((binet_order ha hb hne _).mpr hz)
    (fun j hj hj' he => hr j hj hj' ((binet_order ha hb hne _).mp he)),?_⟩
  rw [← sub_eq_zero,binet_difference ha hb,hz,mul_zero]

lemma parameter (h₂ : (2 : K) ≠ 0) (he : 0 < e) (hc : c^2= -1)
    (hz : (1+c)*(1+x)^(2*e)+(1-c)*(1-x)^(2*e) = 0) :
    ∃ y : K, y^(2*e) = c ∧ y+1 ≠ 0 ∧ x=(y-1)/(y+1) := by
  have hc' : 1+c ≠ 0 := by
    intro hn
    apply h₂
    linear_combination (1-c)*hn+hc
  have hh : (1+x)^(2*e) = c*(1-x)^(2*e) := by
    apply mul_left_cancel₀ hc'
    linear_combination hz - (1-x)^(2*e)*hc
  have hne : 1-x ≠ 0 := by
    intro hx
    have h : x=1 := (sub_eq_zero.mp hx).symm
    rw [hx,zero_pow (by omega : 2*e ≠ 0),mul_zero,h,one_add_one_eq_two] at hh
    exact h₂ (eq_zero_of_pow_eq_zero hh)
  let y := (1+x)/(1-x)
  have hy : y+1 = 2/(1-x) := by unfold y;field_simp;ring
  have hny : y+1 ≠ 0 := by rw [hy];exact div_ne_zero h₂ hne
  refine ⟨y,?_,hny,?_⟩
  · unfold y
    rw [div_pow,div_eq_iff (pow_ne_zero _ hne),hh]
  rw [eq_div_iff hny,hy]
  unfold y
  field_simp
  ring

/-- Every root of the actual positive row maps to a power equation. -/
theorem row_parameter (h₂ : (2 : K) ≠ 0) (he : 0 < e)
    (ha : a+b=1) (hb : a*b = -1) (ho : Odd h)
    (hq : IsPrimitiveRoot (-a^2) h) (heq : a^h=b^h)
    (hx : P (2*(h*e)) x = 0) :
    ∃ y : K, y^(4*e) = -1 ∧ y+1 ≠ 0 ∧ x^h=(y-1)/(y+1) := by
  obtain ⟨c,hc,hh⟩ := odd_rank_identity ha hb ho hq heq e
  obtain ⟨y,hy,hny,hxy⟩ := parameter h₂ he hc ((hh x).symm.trans (by rw [hx,mul_zero]))
  refine ⟨y,?_,hny,hxy⟩
  rw [show 4*e=2*e*2 by omega,pow_mul,hy,hc]

end FibRoot.Rank
