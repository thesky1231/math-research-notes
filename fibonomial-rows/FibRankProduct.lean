import FibTransform
import Mathlib.FieldTheory.KummerExtension

/-!
# A product over blocks of odd Fibonacci rank

We diagonalize the two-row recurrence for the positive Fibonomial
polynomial.  A primitive root of odd order turns each complete
block into a square.  The final conclusion is an identity over any
field with the elementary Binet data, including the repeated-root
case in characteristic five.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Rank

open Polynomial Finset

variable {K : Type*} [Field K] {a b i q : K} {h m e : ℕ}

lemma power_fibonacci (ha : a^2 = a+1) (n : ℕ) :
    a^(n+1) = (F n : K) + (F (n+1) : K)*a := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,show n+1+1=n+2 by omega,nextF,Int.cast_add]
    linear_combination (F (n+1) : K) * ha

lemma power_lucas (ha : a+b=1) (hb : a*b = -1) (n : ℕ) :
    (L n : K) = a^n+b^n := by
  have ha' : a^2=a+1 := by linear_combination a*ha-hb
  have hb' : b^2=b+1 := by linear_combination b*ha-hb
  cases n with
  | zero => norm_num [L,F]
  | succ n =>
    rw [power_fibonacci ha',power_fibonacci hb']
    unfold L
    rw [show n+1+1=n+2 by omega,nextF]
    push_cast
    linear_combination -(F (n+1) : K)*ha

lemma root_ratio (hab : a*b = -1) : (-a^2)⁻¹ = -b^2 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [neg_mul_neg,← mul_pow,mul_comm b,hab]
  simp

private lemma half_turn (h : i^2 = -1) (m : ℕ) : (((-1 : K)^m)*i)^2 = -1 := by
  rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow,one_mul,h]

theorem signed_product (hi : i^2 = -1) (m : ℕ) (x : K) :
    P (2*m) x + ((-1)^m*i)*P (2*m) (-x) =
      (1+(-1)^m*i) * ∏ j ∈ range m,
        (1+x^2 + ((-1)^j*i)*(L (2*j+1) : K)*x) := by
  induction m with
  | zero => simp [P,row,zero]
  | succ m ih =>
    rw [P_step,P_step,neg_neg,neg_sq,prod_range_succ,pow_succ (-1 : K) m]
    have ht := half_turn hi m
    let s := (-1 : K)^m*i
    have he : s^2 = -1 := ht
    have hmul : (-s)*(1+s)=1-s := by linear_combination -he
    calc
      _ = (-s)*(P (2*m) x + s*P (2*m) (-x))*
          (1+x^2+s*(L (2*m+1) : K)*x) := by
            unfold s
            linear_combination ((L (2*m+1):K)*x*P (2*m) x + (1+x^2)*P (2*m) (-x) +
              (-1)^m*i*(L (2*m+1):K)*x*P (2*m) (-x)) * ht
      _ = _ := by
        rw [show P (2*m) x + s*P (2*m) (-x) = _ from ih]
        rw [← mul_assoc (-s),hmul]
        unfold s
        ring

lemma periodic_linear (ho : Odd h) (hq : IsPrimitiveRoot q h) (x : K) (e : ℕ) :
    (∏ j ∈ range (h*e), (1 + q^j*x)) = (1 + x^h)^e := by
  have base := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hq ho.pos
    (rfl : (-x)^h=(-x)^h))
  simp only [eval_sub,eval_X,eval_pow,eval_C,eval_prod,ho.neg_pow,one_pow,mul_neg,sub_neg_eq_add]
    at base
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ,prod_range_add,ih,pow_succ]
    congr 1
    rw [base]
    apply prod_congr rfl
    intro j _
    rw [pow_add,pow_mul,hq.pow_eq_one,one_pow,one_mul]

lemma signed_quadratic (ha : a+b=1) (hb : a*b = -1) (hi : i^2 = -1) (j : ℕ) (x : K) :
    1 + x^2 + ((-1)^j*i)*(L (2*j+1) : K)*x =
      (1+(-a^2)^j*(i*a*x))*(1+(-b^2)^j*(i*b*x)) := by
  rw [power_lucas ha hb, pow_succ a, pow_succ b, pow_mul a, pow_mul b,
    neg_pow,neg_pow]
  have hp : ((a^2)^j*(b^2)^j) = 1 := by
    rw [← mul_pow, ← mul_pow,hb,neg_sq,one_pow,one_pow]
  have hsg : ((-1 : K)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j 2,pow_mul,neg_sq,one_pow,one_pow]
  have hprod : ((-1 : K)^j)^2 * (a^2)^j*(b^2)^j * i^2 * (a*b) = 1 := by
    rw [hsg,one_mul,hp,hi,hb]
    ring
  linear_combination -x^2*hprod


theorem product_blocks (ha : a+b=1) (hb : a*b = -1)
    (ho : Odd h) (hq : IsPrimitiveRoot (-a^2) h) (heq : a^h=b^h)
    (hi : i^2=-1) (x : K) (e : ℕ) :
    P (2*(h*e)) x + ((-1)^(h*e)*i)*P (2*(h*e)) (-x) =
      (1+(-1)^(h*e)*i) * (1+(i*a)^h*x^h)^(2*e) := by
  have hq' := hq.inv
  rw [root_ratio hb] at hq'
  rw [signed_product hi]
  simp_rw [signed_quadratic ha hb hi]
  rw [prod_mul_distrib,periodic_linear ho hq,periodic_linear ho hq',mul_pow (i*a),mul_pow (i*b),
    mul_pow i b,← heq,← mul_pow i a,pow_mul _ 2 e,← mul_pow,sq]

lemma signed_choice (hb : a*b = -1) (ho : Odd h) (heq : a^h=b^h) :
    ∃ i : K, i^2 = -1 ∧ (i*a)^h=1 := by
  have ha : (a^h)^2 = -1 := by
    rw [sq,show a^h*a^h=a^h*b^h by rw [heq],← mul_pow,hb,ho.neg_one_pow]
  have hv : ((a^h*a)^h)^2=1 := by
    rw [mul_pow,mul_pow,← pow_mul,mul_comm h 2,pow_mul,ha,ho.neg_one_pow]
    ring
  rcases sq_eq_one_iff.mp hv with h₁|h₁
  · exact ⟨a^h,ha,h₁⟩
  exact ⟨-(a^h),by rw [neg_sq,ha],by rw [neg_mul,ho.neg_pow,h₁,neg_neg]⟩

/-- Identity (2) in the odd-rank note.  The square root of minus one
is determined up to the choice of sign in the fractional parameter. -/
theorem odd_rank_identity (ha : a+b=1) (hb : a*b = -1)
    (ho : Odd h) (hq : IsPrimitiveRoot (-a^2) h) (heq : a^h=b^h) (e : ℕ) :
    ∃ c : K, c^2 = -1 ∧ ∀ x : K, 2*P (2*(h*e)) x =
      (1+c)*(1+x^h)^(2*e)+(1-c)*(1-x^h)^(2*e) := by
  obtain ⟨i,hi,hplus⟩ := signed_choice hb ho heq
  refine ⟨(-1)^(h*e)*i, half_turn hi _, ?_⟩
  intro x
  have h₁ := product_blocks ha hb ho hq heq hi x e
  have h₂ := product_blocks ha hb ho hq heq (show (-i)^2=-1 by rw [neg_sq,hi]) x e
  rw [hplus,one_mul] at h₁
  rw [neg_mul,ho.neg_pow,hplus,neg_one_mul,mul_neg,← sub_eq_add_neg,
      ← sub_eq_add_neg] at h₂
  linear_combination h₁+h₂

end FibRoot.Rank
