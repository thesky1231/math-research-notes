import FibRankDivisor
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# An automatic case of the two-prime criterion

For primes h and p=2h-1 with 5 a quadratic nonresidue modulo p,
the prime p has Fibonacci rank h and no extra order tests are needed.
-/

namespace FibRoot.Rank

open Polynomial
variable {p h e r t : ℕ}

lemma automatic_test [Fact p.Prime] (hh : h.Prime) (hp : 2 < p)
    (hph : p+1=2*h) (he : 0 < e) : TorusTest p h e := by
  intro l hl hd
  have hl' : l=h := (Nat.dvd_prime hh).mp hd |>.resolve_left hl.ne_one
  rw [hl',hph,Nat.mul_div_cancel _ hh.pos]
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun hv => (not_le.mpr hp) (Nat.le_of_dvd (by decide) hv)
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  have hu : IsUnit (C (-(2:ZMod p)^2)) := (neg_ne_zero.mpr (pow_ne_zero 2 h₂)).isUnit.map C
  rw [show (X-1 : (ZMod p)[X])^2-(X+1)^2=C (-(2:ZMod p)^2)*X by
    rw [map_neg,map_pow,map_ofNat];ring, isCoprime_mul_unit_left_right hu]
  refine ⟨1,-X^(4*e-1),?_⟩
  rw [neg_mul,← pow_succ,show 4*e-1+1=4*e by omega]
  ring

private lemma order_aux [Fact p.Prime] {K : Type} [Field K] [CharP K p] [IsAlgClosed K] (hh : h.Prime) (ho : Odd h)
    (hph : p+1=2*h) (hn₅' : (5 : K) ≠ 0) (hs' : (5 : K)^(p/2)= -1) :
    p ∣ Nat.fib h ∧ (∀ j : ℕ, 0<j → j<h → ¬p ∣ Nat.fib j) := by
  have hp : 2 < p := by have := hh.two_le; omega
  have h₂ : (2 : K) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun hv => (not_le.mpr hp) (Nat.le_of_dvd (by decide) hv)
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K p 2).mp hn)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (show 0 < 2 by decide)
  have hsp : s^p= -s := by
    rw [show s^p=s^(2*(p/2)+1) from congrArg (fun n : ℕ => s^n) (by omega)]
    rw [pow_succ,pow_mul,hs,hs',neg_one_mul]
  let a := (1+s)/2
  let b := (1-s)/2
  have ha : a+b=1 := by unfold a b;field_simp;ring
  have hb : a*b= -1 := by unfold a b;field_simp;linear_combination -hs
  have hab : a ≠ b := by
    intro he
    have hu := (div_left_inj' h₂).mp he
    have hzero : s=0 := (mul_eq_zero.mp (show (2:K)*s=0 by linear_combination hu)).resolve_left h₂
    rw [hzero,zero_pow (by decide : 2 ≠ 0)] at hs
    exact hn₅' hs.symm
  have hpa : a^p=b := by
    change frobenius K p ((1+s)/2) = (1-s)/2
    rw [map_div₀,map_add,map_one,map_ofNat,frobenius_def,hsp,sub_eq_add_neg]
  have hq : (-a^2)^h = 1 := by
    rw [ho.neg_pow,← pow_mul,← hph,pow_succ,hpa,mul_comm b,hb,neg_neg]
  have hne : -a^2 ≠ 1 := by
    intro he
    have h := (binet_order ha hb hab 1).mp (by rwa [pow_one])
    simp [F] at h
  let : Fact h.Prime := ⟨hh⟩
  have hor := orderOf_eq_prime hq hne
  have hequiv (j : ℕ) : p ∣ Nat.fib j ↔ h ∣ j := by
    rw [← CharP.cast_eq_zero_iff K p (Nat.fib j),← hor,orderOf_dvd_iff_pow_eq_one,
      binet_order ha hb hab,F,Int.cast_natCast]
  exact ⟨(hequiv h).mpr (dvd_refl _), fun j hj hl hd =>
    (not_le.mpr hl) (Nat.le_of_dvd hj ((hequiv j).mp hd))⟩

lemma prime_pair_order [Fact p.Prime] (hh : h.Prime) (ho : Odd h)
    (hph : p+1=2*h) (h₅ : ¬IsSquare (5 : ZMod p)) :
    p ∣ Nat.fib h ∧ (∀ j : ℕ, 0<j → j<h → ¬p ∣ Nat.fib j) := by
  let K := AlgebraicClosure (ZMod p)
  have hn₅ : (5 : ZMod p) ≠ 0 := by intro hz; rw [hz] at h₅; exact h₅ IsSquare.zero
  have hpow : (5 : ZMod p)^(p/2)= -1 := by
    exact (ZMod.pow_div_two_eq_neg_one_or_one p hn₅).resolve_left
      (mt (ZMod.euler_criterion p hn₅).mpr h₅)
  let j := algebraMap (ZMod p) K
  have hj : j (5 : ZMod p) = (5:K) := map_ofNat j 5
  have h₁ := j.injective.ne hn₅
  have h₂ := congrArg j hpow
  rw [hj,map_zero] at h₁
  rw [map_pow,hj,map_neg,map_one] at h₂
  exact order_aux hh ho hph h₁ h₂

/-- If h and p=2h-1 are primes and 5 is a nonsquare modulo p, the
criterion holds at half-degree h times half the two-part of h-1. -/
theorem prime_pair [Fact p.Prime] (hh : h.Prime) (hph : p+1=2*h)
    (h₅ : ¬IsSquare (5 : ZMod p)) (ht : Odd t) (hp : p=4*2^r*t+1) :
    Irreducible ((positiveRow (2*(h*2^r))).map (Int.castRingHom ℚ)) := by
  have hne : p ≠ 5 := by
    intro he
    have hn : (5 : ZMod p) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 5 p).mpr (by rw [he])
    rw [hn] at h₅
    exact h₅ IsSquare.zero
  have hp' : 2 < p := by have := hh.two_le;omega
  have ho : Odd h := by
    rw [mul_assoc] at hp
    exact ⟨2^r*t,by omega⟩
  obtain ⟨hz,hr⟩ := prime_pair_order hh ho hph h₅
  exact two_prime_criterion hne ho (by rw [hph];exact dvd_mul_left _ _) hz hr ht hp
    (automatic_test hh hp' hph (Nat.two_pow_pos _))

end FibRoot.Rank
