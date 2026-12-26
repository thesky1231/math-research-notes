import FibObstruction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Monic

/-!
# The norm transform of an even Fibonomial row

Write f(T) = u(-T²) + T v(-T²). Its norm polynomial is
u(X)² + X v(X)². We prove that it is multiplicative, and give the
sum of two products for the norm of the Dickson polynomial Q.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples

open Polynomial Finset

noncomputable section

def pack (u v : ℤ[X]) : ℤ[X] :=
  u.comp (-(X^2)) + X * v.comp (-(X^2))

def form (u v : ℤ[X]) : ℤ[X] := u^2 + X * v^2

def M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
  ∏ j ∈ range m, (C (w j) + z)

theorem unpack (f : ℤ[X]) : ∃ u v : ℤ[X], f = pack u v := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp [pack]⟩
  | add f g hf hg =>
    obtain ⟨u, v, rfl⟩ := hf
    obtain ⟨u', v', rfl⟩ := hg
    exact ⟨u + u', v + v', by simp only [pack, add_comp]; ring⟩
  | monomial n a ih =>
    obtain ⟨u, v, h⟩ := ih
    refine ⟨-(X * v), u, ?_⟩
    rw [pow_succ, ← mul_assoc, h]
    simp only [pack, neg_comp, mul_comp, X_comp]
    ring

def Phi (f : ℤ[X]) : ℤ[X] :=
  form (unpack f).choose (unpack f).choose_spec.choose

lemma phi_data (f : ℤ[X]) : ∃ u v, f = pack u v ∧ Phi f = form u v :=
  ⟨_, _, (unpack f).choose_spec.choose_spec, rfl⟩

end

theorem phi_square (f : ℤ[X]) :
    (Phi f).comp (-(X^2)) = f * f.comp (-X) := by
  obtain ⟨u, v, hf, hp⟩ := phi_data f
  rw [hp, hf]
  simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
  ring

lemma comp_injective {R : Type*} [CommRing R] [IsDomain R] {p q z : R[X]}
    (hz : z.natDegree ≠ 0) (h : p.comp z = q.comp z) : p = q := by
  have hc : (p-q).comp z = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.mp hc with hp | ⟨_, he⟩
  · exact sub_eq_zero.mp hp
  exact (hz (by rw [he, natDegree_C])).elim

lemma phi_pack (u v : ℤ[X]) : Phi (pack u v) = form u v := by
  apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
  rw [phi_square]
  simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
  ring

theorem phi_mul (f g : ℤ[X]) : Phi (f*g) = Phi f * Phi g := by
  apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
  rw [phi_square, mul_comp, mul_comp, phi_square, phi_square]
  ring

lemma phi_value (f : ℤ[X]) (a : ℤ) :
    ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2 := by
  obtain ⟨u, v, _, h⟩ := phi_data f
  refine ⟨u.eval (a^2), a * v.eval (a^2), ?_⟩
  simp only [h, form, eval_add, eval_pow, eval_mul, eval_X]
  ring

lemma Q_poly_step (m : ℕ) :
    Q (m+1) = C (L (2*m+1)) * Q m + C ((-1 : ℤ)^m) * X * (Q m).comp (-X) := by
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_neg, Q_step]

lemma pack_step (u v : ℤ[X]) (a b : ℤ) :
    C a * pack u v + C b * X * (pack u v).comp (-X) =
      pack (C a * u + C b * X * v) (C a * v + C b * u) := by
  simp only [pack, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq, C_comp]
  ring

theorem projected (m : ℕ) :
    ∃ u v, Q m = pack u v ∧ ∀ z : ℤ[X],
      (u.comp (z^2) + z * v.comp (z^2))^2 = (M m z)^2 := by
  induction m with
  | zero =>
    refine ⟨1, 0, ?_, ?_⟩
    · simp [Q, pack, row, zero]
    intro z
    simp [M]
  | succ m ih =>
    obtain ⟨u, v, he, hp⟩ := ih
    let a := L (2*m+1)
    let b := (-1 : ℤ)^m
    refine ⟨C a * u + C b * X * v, C a * v + C b * u, ?_, ?_⟩
    · rw [Q_poly_step, he, pack_step]
    intro z
    have hsign : C b * C b = (1 : ℤ[X]) := by
      rw [← map_mul, sign_square, map_one]
    have hcoeff : (C a + C b * z)^2 = (C (w m) + z)^2 := by
      have hw : C (w m) = C b * C a := by unfold w a b; rw [map_mul]
      rw [hw]
      linear_combination (z^2 - (C a)^2) * hsign
    have hstep : M (m + 1) z = M m z * (C (w m) + z) := by simp [M, prod_range_succ]
    simp only [add_comp, mul_comp, X_comp, C_comp]
    rw [hstep, mul_pow, ← hp, ← hcoeff, ← mul_pow]
    ring

theorem norm_products (m : ℕ) (z : ℤ[X]) :
    2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2 := by
  obtain ⟨u, v, hq, h⟩ := projected m
  rw [← h z, ← h (-z), neg_sq, hq, phi_pack]
  simp only [form, add_comp, mul_comp, pow_comp, X_comp]
  ring


noncomputable def red : ℤ[X] →+* (ZMod 2)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

lemma red_C (z : ℤ) : red (C z) = C (z : ZMod 2) := by
  change (C z).map (Int.castRingHom (ZMod 2)) = _
  rw [map_C]
  rfl

lemma red_X : red X = X := Polynomial.map_X _

lemma red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _

lemma red_coeff (f : ℤ[X]) (k : ℕ) : (red f).coeff k = (f.coeff k : ZMod 2) := by
  change (f.map (Int.castRingHom (ZMod 2))).coeff k = _
  rw [coeff_map]
  rfl

lemma red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
  eval_map_apply (Int.castRingHom (ZMod 2)) x

lemma frobenius_two (P : (ZMod 2)[X]) : P.comp (X ^ 2) = P ^ 2 := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [C_comp, ← map_pow, show a^2 = a from (by decide : ∀ t : ZMod 2, t ^ 2 = t) a]
  | add p q hp hq =>
    rw [add_comp, hp, hq, add_sq, (CharTwo.two_eq_zero : (2 : (ZMod 2)[X]) = 0), zero_mul, zero_mul, add_zero]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, mul_comp, X_comp, h, ← mul_pow]

theorem red_phi (f : ℤ[X]) : red (Phi f) = red f := by
  obtain ⟨u,v,h₁,h₂⟩ := phi_data f
  rw [h₂, h₁]
  simp only [pack, form, red_comp, map_add, map_mul, red_X, map_pow, map_neg,
    CharTwo.neg_eq, frobenius_two]

theorem red_Q (m : ℕ) : red (Q m) = red (M m X) := by
  induction m with
  | zero => simp [Q, row, zero, M]
  | succ m ih =>
    rw [Q_poly_step, show M (m+1) X = M m X * (C (w m)+X) by simp [M,prod_range_succ]]
    simp only [w, map_add, map_mul, red_comp, red_X, map_neg, map_pow, map_one,
      CharTwo.neg_eq, one_pow, one_mul, comp_X, ih]
    ring

theorem Q_monic (m : ℕ) : (Q m).Monic ∧ (Q m).natDegree = m := by
  induction m with
  | zero => simp [Q, row, zero]
  | succ m ih =>
    let high := C ((-1 : ℤ)^m) * X * (Q m).comp (-X)
    have hd : high.natDegree = m + 1 := by
      unfold high
      rw [mul_assoc, natDegree_C_mul (by simp), natDegree_X_mul (by simp [ih.1.ne_zero]),
          natDegree_comp, ih.2, natDegree_neg, natDegree_X, mul_one]
    have hm : high.Monic := by
      unfold high
      rw [Monic, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
        leadingCoeff_comp (by simp), ih.1.leadingCoeff, ih.2, leadingCoeff_neg, leadingCoeff_X]
      simpa using sign_square m
    have lo : (C (L (2*m+1)) * Q m).natDegree < high.natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C, zero_add, ih.2, hd]
      omega
    rw [Q_poly_step]
    exact ⟨hm.add_of_right (degree_lt_degree lo), (natDegree_add_eq_right_of_natDegree_lt lo).trans hd⟩

end FibRoot.Triples
