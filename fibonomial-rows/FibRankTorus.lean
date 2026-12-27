import FibRankParameter
import Mathlib.FieldTheory.Finite.Basic

/-!
# Odd divisibility of degrees from a second prime

The finite tests are polynomial coprimality over the prime field.
This separates the arithmetic test on (p,h,e) from a field in which
a hypothetical divisor has a root.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Rank

open Polynomial

variable {p h e d t : ℕ} {K : Type*} [Field K] {x y w : K}

/-- Both choices of the fourth root of unity are tested at once.
For y^(4e) = -1 this excludes small orders of (y-1)/(y+1). -/
def TorusTest (p h e : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ h →
    IsCoprime ((X : (ZMod p)[X])^(4*e)+1)
      ((X-1)^((p+1)/l)-(X+1)^((p+1)/l))

theorem TorusTest.ne_one [Fact p.Prime] [Algebra (ZMod p) K]
    (test : TorusTest p h e) (hy : y^(4*e) = -1) (hy' : y+1 ≠ 0)
    {l : ℕ} (hl : l.Prime) (hd : l ∣ h) :
    ((y-1)/(y+1))^((p+1)/l) ≠ 1 := by
  intro he
  rw [div_pow,div_eq_iff (pow_ne_zero _ hy'),one_mul] at he
  have hc : IsCoprime (aeval y ((X : (ZMod p)[X])^(4*e)+1))
      (aeval y ((X-1)^((p+1)/l)-(X+1)^((p+1)/l) : (ZMod p)[X])) :=
    (test l hl hd).map (aeval y).toRingHom
  rw [map_add,map_pow,aeval_X,map_one,hy,neg_add_cancel,map_sub,map_pow,map_pow,
    map_sub,map_add,aeval_X,map_one,he,sub_self] at hc
  exact not_isCoprime_zero_zero hc

theorem torus_norm [Fact p.Prime] [CharP K p] (ht : Odd t)
    (hp : p = 4*e*t+1) (h₂ : (2 : K) ≠ 0)
    (hy : y^(4*e) = -1) (hy' : y+1 ≠ 0) :
    ((y-1)/(y+1))^(p+1)=1 := by
  have hpy : y^p = -y := by
    rw [hp,pow_succ,pow_mul,hy,ht.neg_one_pow,neg_one_mul]
  have hny : y-1 ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz,one_pow] at hpy
    apply h₂
    linear_combination hpy
  have he : ((y-1)/(y+1))^p = (-y-1)/(-y+1) := by
    change frobenius K p _ = _
    rw [map_div₀,map_sub,map_add,map_one,frobenius_def,hpy]
  rw [pow_succ,he,show -y-1 = -(y+1) by ring,show -y+1 = -(y-1) by ring,neg_div_neg_eq]
  field_simp

lemma order_test [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (ht : Odd t) (hp : p = 4*e*t+1) (h₂ : (2 : K) ≠ 0)
    (ho : Odd h) (hd : h ∣ p+1) (test : TorusTest p h e)
    (hy : y^(4*e) = -1) (hy' : y+1 ≠ 0) (hxy : x^h=(y-1)/(y+1)) :
    orderOf (x^(p+1))=h := by
  apply orderOf_eq_of_pow_and_pow_div_prime ho.pos
  · rw [← pow_mul,mul_comm _ h,pow_mul,hxy]
    exact torus_norm ht hp h₂ hy hy'
  intro l hl hld
  have hld' : l ∣ p+1 := dvd_trans hld hd
  have hm : (p+1)*(h/l) = h*((p+1)/l) := by
    calc
      _ = (l*((p+1)/l))*(h/l) := by rw [Nat.mul_div_cancel' hld']
      _ = (l*(h/l))*((p+1)/l) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hld]
  rw [← pow_mul,hm,pow_mul,hxy]
  exact test.ne_one hy hy' hl hld

private lemma orbit_step (hw : w = x^(p+1)) (hn : w^(p+1)=1) :
    w^(p^2) = w ∧ x^(p^2)*w^2=x := by
  have h : w^p*w=1 := by rwa [← pow_succ]
  have hh : w^(p^2)*w^p=1 := by rw [sq,pow_mul,← mul_pow,h,one_pow]
  have hxd : x^(p^2)*w=x*w^p := by
    rw [hw,pow_succ x p,sq p,pow_mul x p p,mul_pow]
    ring
  constructor
  · calc
      _ = w^(p^2)*(w^p*w) := by rw [h,mul_one]
      _ = w := by rw [← mul_assoc,hh,one_mul]
  rw [sq w,← mul_assoc,hxd,mul_assoc,h,mul_one]

lemma orbit_power (hw : w=x^(p+1)) (hn : w^(p+1)=1) (d : ℕ) :
    x^(p^(2*d))*w^(2*d)=x := by
  obtain ⟨hw',hx'⟩ := orbit_step hw hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,pow_add p,pow_mul x,pow_add w,← mul_assoc,
      show w^(2*d)=(w^(2*d))^(p^2) by rw [← pow_mul,mul_comm _ (p^2),pow_mul w (p^2),hw'],
      ← mul_pow,ih,hx']

/-- Any field degree in which x occurs is divisible by the odd rank. -/
theorem orbit_degree (ho : Odd h) (hd : h ∣ p+1)
    (hw : orderOf (x^(p+1))=h) (hx : x^(p^d)=x) : h ∣ d := by
  have hn : (x^(p+1))^(p+1)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hw]; exact hd)
  have hnx : x ≠ 0 := by intro h; simp [h] at hn
  have hh := orbit_power (x:=x) (w:=x^(p+1)) rfl hn d
  rw [two_mul,pow_add,pow_mul,hx,hx] at hh
  have he := mul_left_cancel₀ hnx (hh.trans (mul_one x).symm)
  have hdiv := orderOf_dvd_of_pow_eq_one he
  rw [hw,← two_mul] at hdiv
  exact ho.coprime_two_right.dvd_of_dvd_mul_left hdiv

theorem rank_divides_degree [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] (ht : Odd t) (hp : p=4*e*t+1)
    (h₂ : (2 : K) ≠ 0) (h₅ : (5 : K) ≠ 0) (he : 0<e)
    (ho : Odd h) (hd : h ∣ p+1) (hz : (F h : K)=0)
    (hr : ∀ j : ℕ, 0 < j → j < h → (F j : K) ≠ 0)
    (test : TorusTest p h e) (hx : P (2*(h*e)) x=0) (hx' : x^(p^d)=x) :
    h ∣ d := by
  obtain ⟨a,b,ha,hb,hq,heq⟩ := rank_binet h₂ h₅ ho hz hr
  obtain ⟨y,hy,hy',hxy⟩ := row_parameter h₂ he ha hb ho hq heq hx
  exact orbit_degree ho hd (order_test ht hp h₂ ho hd test hy hy' hxy) hx'

end FibRoot.Rank
