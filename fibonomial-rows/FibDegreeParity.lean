import FibParity
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Degree parity from the two-adic orientation

A resultant identity over the five-element field avoids adjoining any
roots. The reduction of the norm at 1 determines the parity of the
rational factor degree.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

local instance five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def red5 : ℤ[X] →+* (ZMod 5)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 5))

lemma red5_C (t : ℤ) : red5 (C t) = C (t : ZMod 5) := by
  change (C t).map (Int.castRingHom (ZMod 5)) = _
  rw [map_C]
  rfl

lemma red5_X : red5 X = X := Polynomial.map_X _

lemma red5_comp (f g : ℤ[X]) :
    red5 (f.comp g) = (red5 f).comp (red5 g) := Polynomial.map_comp _ _ _

lemma red5_eval (f : ℤ[X]) (x : ℤ) :
    (red5 f).eval (x : ZMod 5) = ((f.eval x : ℤ) : ZMod 5) :=
  eval_map_apply (Int.castRingHom (ZMod 5)) x

lemma lucas_five (j : ℕ) : (L (2*j+1) : ZMod 5) = (-1)^j := by
  have h := w_mod_five j
  unfold w at h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have hsq : (-1 : ZMod 5)^j * (-1)^j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h' := congrArg (fun x : ZMod 5 => (-1)^j * x) h
  simpa only [← mul_assoc, hsq,one_mul,mul_one] using h'

lemma step_five (m : ℕ) :
    red5 (Q (m+1)) = C ((-1 : ZMod 5)^m) *
      (red5 (Q m) + X * (red5 (Q m)).comp (-X)) := by
  rw [Q_poly_step, map_add, map_mul, map_mul, map_mul, red5_comp,
    red5_X, map_neg, red5_X, red5_C, red5_C, Int.cast_pow, Int.cast_neg,
    Int.cast_one, lucas_five]
  ring

noncomputable def eps (m : ℕ) : ZMod 5 := ∏ j ∈ range m, (-1)^j

lemma project_five (m : ℕ) {r : ZMod 5} (hr : r ^ 2 = -1) :
    red5 (Q m) + C r * (red5 (Q m)).comp (-X) =
      C (eps m * (1+r)) * (1 - C r * X)^m := by
  induction m with
  | zero => simp [Q, row, zero, eps]
  | succ m ih =>
    have hr' : C r ^ 2 = (-1 : (ZMod 5)[X]) := by rw [← map_pow,hr,map_neg,map_one]
    have hε : eps (m+1) = eps m * (-1)^m := by simp [eps,prod_range_succ]
    rw [step_five, mul_comp, C_comp, add_comp, mul_comp, X_comp,
      comp_assoc, neg_comp, X_comp, neg_neg, comp_X, hε, pow_succ]
    calc
      _ = C ((-1 : ZMod 5)^m) * (1-C r*X) *
          (red5 (Q m) + C r * (red5 (Q m)).comp (-X)) := by
        linear_combination (C ((-1 : ZMod 5)^m) * X * (red5 (Q m)).comp (-X)) * hr'
      _ = _ := by rw [ih]; simp only [map_mul]; ring

theorem shape_five (m : ℕ) :
    red5 (Q m) ∣ (X - C 2)^m - C (3 * (-1)^m) * (X - C (-2))^m := by
  have h₁ := project_five m (by decide : (2 : ZMod 5)^2 = -1)
  have h₂ := project_five m (by decide : (-2 : ZMod 5)^2 = -1)
  have l₁ : (1 : (ZMod 5)[X]) - C 2 * X = C (-2) * (X - C (-2)) := by
    rw [mul_sub, ← map_mul, show (-2 : ZMod 5)*(-2) = -1 by decide, map_neg, map_neg, map_one]
    ring
  have l₂ : (1 : (ZMod 5)[X]) - C (-2) * X = C 2 * (X - C 2) := by
    rw [mul_sub, ← map_mul, show (2 : ZMod 5)*2 = -1 by decide, map_neg, map_neg, map_one]
    ring
  rw [l₁, show (1 : ZMod 5)+2=3 by decide, mul_pow,
    show (-2 : ZMod 5) = -1 * 2 by ring, map_mul C (-1), mul_pow] at h₁
  rw [l₂, show (1 : ZMod 5)+(-2) = -1 by decide, map_neg C 2, mul_pow] at h₂
  let b := -(eps m * (2 : ZMod 5)^m)
  have hb : b ≠ 0 := by
    unfold b eps
    exact neg_ne_zero.mpr (mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ =>
      pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
  have he : C b * ((X-C 2)^m - C (3*(-1)^m)*(X-C (-2))^m) = 2 * red5 (Q m) := by
    have h := congrArg₂ (· + ·) h₁ h₂
    unfold b
    simp only [map_mul,map_neg,map_pow,map_one] at h ⊢
    linear_combination -h
  have hu : IsUnit (C b) := hb.isUnit.map C
  rw [← hu.dvd_mul_left, he]
  exact dvd_mul_left _ _


private lemma resultant_relation {m : ℕ} {c : ZMod 5} {F : (ZMod 5)[X]}
    (hf : F ≠ 0) (hdeg : F.natDegree ≤ m)
    (h : F ∣ (X - C 2)^m - C c * (X - C (-2))^m) :
    F.eval 2 ^ m = c ^ F.natDegree * F.eval (-2) ^ m := by
  obtain ⟨u,hu⟩ := h
  have hd : u.natDegree + F.natDegree ≤ m := by
    by_cases hz : u=0
    · simpa [hz] using hdeg
    rw [add_comm,← natDegree_mul hf hz,← hu]
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · simp
    apply le_trans natDegree_mul_le
    simp
  have hres := resultant_add_mul_right F (C c * (X-C (-2))^m) u
    F.natDegree m hd le_rfl
  rw [← hu, add_sub_cancel, resultant_X_sub_C_pow_right _ _ _ _ le_rfl,
    resultant_C_mul_right, resultant_X_sub_C_pow_right _ _ _ _ le_rfl] at hres
  rw [mul_left_comm (c ^ F.natDegree)] at hres
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hres

lemma factor_degree_five {m : ℕ} {f g : ℤ[X]} (hfg : Q m = f*g) :
    (red5 f).natDegree = f.natDegree ∧ f.natDegree ≤ m ∧ red5 f ≠ 0 := by
  have hm := (Q_monic m).1
  have hn : f*g ≠ 0 := hfg ▸ hm.ne_zero
  have hn' : red5 f * red5 g ≠ 0 := by
    rw [← map_mul, ← hfg]
    exact (hm.map (Int.castRingHom (ZMod 5))).ne_zero
  have he : (red5 (Q m)).natDegree = (Q m).natDegree :=
    hm.natDegree_map (Int.castRingHom (ZMod 5))
  have hs := (Q_monic m).2
  rw [hfg,map_mul,natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  rw [hfg,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hs
  have hf : (red5 f).natDegree ≤ f.natDegree := natDegree_map_le
  have hg : (red5 g).natDegree ≤ g.natDegree := natDegree_map_le
  exact ⟨by omega,by omega,left_ne_zero_of_mul hn'⟩

lemma eval_norm_five (f : ℤ[X]) :
    (((Phi f).eval 1 : ℤ) : ZMod 5) = (red5 f).eval 2 * (red5 f).eval (-2) := by
  have h := congrArg red5 (phi_square f)
  rw [red5_comp,map_neg,map_pow,red5_X,map_mul,red5_comp,map_neg,red5_X] at h
  have he := congrArg (Polynomial.eval 2) h
  rw [eval_comp,eval_neg,eval_pow,eval_X,eval_mul,eval_comp,eval_neg,eval_X,
    show -(2 : ZMod 5)^2=((1 : ℤ) : ZMod 5) by decide,red5_eval] at he
  exact he

theorem degree_parity {m : ℕ} {f g : ℤ[X]} (hfg : Q m=f*g)
    (hs : (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1) : Even f.natDegree := by
  obtain ⟨hd,hdeg,hf⟩ := factor_degree_five hfg
  have hdiv : red5 f ∣ red5 (Q m) := by rw [hfg,map_mul]; exact dvd_mul_right _ _
  have h := resultant_relation hf (hd.trans_le hdeg) (dvd_trans hdiv (shape_five m))
  rw [hd] at h
  rw [eval_norm_five f] at hs
  obtain ⟨hsq,hne⟩ :=
    (show ∀ x y : ZMod 5, (x*y)^2=1 → x^2=y^2 ∧ y ≠0 by decide) _ _ hs
  have he := congrArg (fun z : ZMod 5 => z^2) h
  have hc : (3*(-1 : ZMod 5)^m)^2 = -1 := by
    rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul, neg_sq,one_pow,one_pow]
    decide
  have eq (x : ZMod 5) (k : ℕ) : (x^k)^2=(x^2)^k := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
  rw [mul_pow,eq _ m,eq _ m,hsq,eq _ f.natDegree,hc] at he
  have hu : (-1 : ZMod 5)^f.natDegree = 1 :=
    mul_right_cancel₀ (pow_ne_zero m (pow_ne_zero 2 hne)) (he.symm.trans (one_mul _).symm)
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · exact heven
  rw [hodd.neg_one_pow] at hu
  exact (by decide : (-1 : ZMod 5) ≠ 1) hu |>.elim

end FibRoot.Triples.Gap
