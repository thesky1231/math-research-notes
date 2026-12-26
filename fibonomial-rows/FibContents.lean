import FibBlocks
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# An elementary two-adic factor separation criterion

A normalized constant reduction at scale 2^d, with content exponent
one less than d times a nonzero coefficient index, prevents both
integer factors from vanishing at the same point modulo two.
-/

namespace FibRoot.Triples

open Polynomial Finset

variable {f g : ℤ[X]} {k l : ℕ}

private lemma units_two {A B : (ZMod 2)[X]} (h : A*B=1) : A=1 ∧ B=1 := by
  have ha := left_ne_zero_of_mul_eq_one h
  have hb := right_ne_zero_of_mul_eq_one h
  have hd := natDegree_mul ha hb
  rw [h, natDegree_one] at hd
  have he := eq_C_of_natDegree_eq_zero (show A.natDegree=0 by omega)
  have hv : A.coeff 0 = 1 := by
    by_contra hn
    have hz := (show ∀ t : ZMod 2, t ≠ 1 → t = 0 by decide) _ hn
    rw [hz, C_0] at he
    exact ha he
  rw [hv, C_1] at he
  rw [he, one_mul] at h
  exact ⟨he,h⟩

lemma Scale.twice (h : Scale f k 1) : Scale (2*f) (k+1) 1 := by
  obtain ⟨u,hu,hr⟩ := h
  exact ⟨u, by rw [hu, pow_succ', map_mul, map_ofNat, mul_assoc], hr⟩

lemma Scale.split (h : Scale (f*g) k 1) :
    ∃ u v : ℕ, u+v=k ∧ Scale f u 1 ∧ Scale g v 1 := by
  induction k generalizing f g with
  | zero =>
    have hr := h.zero
    rw [map_mul] at hr
    obtain ⟨ha, hb⟩ := units_two hr
    exact ⟨0,0,rfl,⟨f,by simp,ha⟩,⟨g,by simp,hb⟩⟩
  | succ k ih =>
    have hz : red f * red g = 0 := by
      obtain ⟨u,hu,_⟩ := h
      rw [← map_mul, hu, map_mul, red_C, Int.cast_pow, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : k+1 ≠ 0), C_0, zero_mul]
    rcases mul_eq_zero.mp hz with hf | hg
    · obtain ⟨u, hu⟩ := red_zero_dvd hf
      rw [hu, map_ofNat, mul_assoc] at h
      obtain ⟨a,b,hk,ha,hb⟩ := ih h.cancel
      exact ⟨a+1,b,by omega,by rw [hu,map_ofNat]; exact ha.twice,hb⟩
    obtain ⟨u, hu⟩ := red_zero_dvd hg
    rw [hu, map_ofNat, mul_left_comm] at h
    obtain ⟨a,b,hk,ha,hb⟩ := ih h.cancel
    exact ⟨a,b+1,by omega,ha,by rw [hu,map_ofNat]; exact hb.twice⟩

private lemma scale_cost {j d : ℕ} (hf : Scale (f.comp (C ((2 : ℤ)^d) * X)) k 1)
    (hj : (red f).coeff j ≠ 0) (hj' : j ≠ 0) : k < d*j := by
  obtain ⟨V,hV,hred⟩ := hf
  have he := congrArg (fun q : ℤ[X] => q.coeff j) hV
  rw [comp_C_mul_X_coeff, ← pow_mul, coeff_C_mul] at he
  by_contra! hk
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_le hk
  rw [he', pow_add] at he
  have hp : (2:ℤ)^(d*j) ≠ 0 := pow_ne_zero _ (by decide)
  have hc : f.coeff j = 2^e * V.coeff j := by
    apply mul_left_cancel₀ hp
    rw [mul_comm _ (f.coeff j), he, mul_assoc]
  have hv := red_coeff V j
  rw [hred, coeff_one, if_neg hj'] at hv
  apply hj
  rw [red_coeff, hc, Int.cast_mul, ← hv, mul_zero]

theorem factor_separation {a : ℤ} {d h : ℕ} (hd : 1 ≤ d*h)
    (scale : Scale ((f*g).comp (lin a (2^d))) (d*h-1) 1)
    (nonzero : (red ((f*g).comp (C a+X))).coeff h ≠ 0) :
    ¬ (((f.eval a : ℤ) : ZMod 2) = 0 ∧ ((g.eval a : ℤ) : ZMod 2) = 0) := by
  intro hbad
  obtain ⟨hf,hg⟩ := hbad
  have hz (w : ℤ[X]) (hw : ((w.eval a : ℤ) : ZMod 2) = 0) :
      (red (w.comp (C a+X))).coeff 0 = 0 := by
    rw [red_coeff, coeff_zero_eq_eval_zero, eval_comp]
    simpa using hw
  rw [show lin a (2^d) = (C a+X).comp (C (2^d)*X) by simp [lin],
    ← comp_assoc, mul_comp, mul_comp] at scale
  have hs : Scale (((f.comp (C a+X)).comp (C (2^d)*X)) *
      ((g.comp (C a+X)).comp (C (2^d)*X))) (d*h-1) 1 := by
    simpa only [mul_comp] using scale
  obtain ⟨u,v,he,hu,hv⟩ := hs.split
  apply nonzero
  rw [mul_comp,map_mul,coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hsum : i+j=h := mem_antidiagonal.mp hij
  rw [mul_eq_zero]
  by_contra! hh
  have hi : i ≠ 0 := by
    rintro rfl
    exact hh.1 (hz f hf)
  have hj : j ≠ 0 := by
    rintro rfl
    exact hh.2 (hz g hg)
  have h₁ := scale_cost hu hh.1 hi
  have h₂ := scale_cost hv hh.2 hj
  change u < d*i at h₁
  change v < d*j at h₂
  have hmul : d*i+d*j=d*h := by rw [← mul_add, hsum]
  omega


private lemma even_at_zero (e : ℕ) :
    (red ((Phi (Q (3*e))).comp (C 16+X))).coeff e ≠ 0 := by
  rw [red_comp, mod_two, map_add, red_C, red_X,
    show ((16 : ℤ) : ZMod 2) = 0 by decide, C_0, zero_add, comp_X]
  have h := coeff_X_pow_mul (((X : (ZMod 2)[X])+1)^(2*e)) e 0
  rw [zero_add, coeff_zero_eq_eval_zero ((X+1)^(2*e))] at h
  rw [h]
  simp

private lemma odd_at_zero (e : ℕ) :
    (red ((Phi (Q (3*e))).comp (C 1+X))).coeff (2*e) ≠ 0 := by
  rw [red_comp, mod_two, map_add, red_C, red_X, Int.cast_one, C_1,
    mul_comp, pow_comp, X_comp, pow_comp, add_comp, X_comp, one_comp,
    show (1 : (ZMod 2)[X])+X+1=X by rw [add_comm 1, add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  have h := coeff_mul_X_pow (((1 : (ZMod 2)[X])+X)^e) (2*e) 0
  rw [zero_add, coeff_zero_eq_eval_zero ((1+X)^e)] at h
  rw [h]
  simp

theorem separate_at_sixteen (r : ℕ) (h : Phi (Q (3*2^r)) = f*g) :
    ¬ (((f.eval 16 : ℤ) : ZMod 2) = 0 ∧ ((g.eval 16 : ℤ) : ZMod 2) = 0) := by
  have hs := first_scale r
  have hd := even_at_zero (2^r)
  rw [h] at hs hd
  exact factor_separation (d := 6) (h := 2^r) (by have := Nat.two_pow_pos r; omega) hs hd

theorem separate_at_one (r : ℕ) (h : Phi (Q (3*2^r)) = f*g) :
    ¬ (((f.eval 1 : ℤ) : ZMod 2) = 0 ∧ ((g.eval 1 : ℤ) : ZMod 2) = 0) := by
  have hs := second_scale r
  have hd := odd_at_zero (2^r)
  rw [h] at hs hd
  rw [show 6*2^r=3*(2*2^r) by ring] at hs
  exact factor_separation (d := 3) (h := 2*2^r) (by have := Nat.two_pow_pos r; omega) hs hd

end FibRoot.Triples
