import FibNormTransform

/-!
# Scaled polynomial contents at two residue classes

Normalize each block of three signed Lucas factors before reduction
modulo two. The two scalings will give constant normalized reductions
for half-degrees three times a power of two.
-/

namespace FibRoot.Triples

open Polynomial Finset

/-- A coefficientwise power of two, together with the reduction of the quotient. -/
def Scale (f : ℤ[X]) (k : ℕ) (g : (ZMod 2)[X]) : Prop :=
  ∃ u : ℤ[X], f = C ((2 : ℤ)^k) * u ∧ red u = g

variable {f g : ℤ[X]} {a b : (ZMod 2)[X]} {k l : ℕ}

lemma Scale.mul (hf : Scale f k a) (hg : Scale g l b) :
    Scale (f * g) (k+l) (a*b) := by
  obtain ⟨u,hu,hru⟩ := hf
  obtain ⟨v,hv,hrv⟩ := hg
  refine ⟨u*v, ?_, by rw [map_mul, hru, hrv]⟩
  rw [hu, hv, pow_add, map_mul]
  ring

lemma Scale.add (hf : Scale f k a) (hg : Scale g k b) :
    Scale (f+g) k (a+b) := by
  obtain ⟨u,hu,hru⟩ := hf
  obtain ⟨v,hv,hrv⟩ := hg
  exact ⟨u+v, by rw [hu,hv,mul_add], by rw [map_add,hru,hrv]⟩

lemma Scale.square (hf : Scale f k a) : Scale (f^2) (2*k) (a^2) := by
  rw [sq, two_mul, sq]
  exact hf.mul hf

lemma Scale.zero (hf : Scale f 0 a) : red f = a := by
  obtain ⟨u, hu, h⟩ := hf
  simpa [hu] using h

noncomputable def lin (b d : ℤ) : ℤ[X] := C b + C d * X

private lemma decompose {x k y : ℤ} (h : x % (2*k) = k*y) :
    x = k*(2*(x/(2*k))+y) := by
  have he := Int.emod_add_mul_ediv x (2*k)
  rw [h] at he
  linarith

lemma scale_linear (a b d : ℤ) (k : ℕ) (u v : ℤ)
    (ha : (a+b) % (2 * 2^k) = 2^k*u) (hd : d % (2 * 2^k) = 2^k*v) :
    Scale (C a + lin b d) k (C (u : ZMod 2) + C (v : ZMod 2) * X) := by
  let x := 2*((a+b)/(2*2^k)) + u
  let y := 2*(d/(2*2^k)) + v
  refine ⟨C x + C y*X, ?_, ?_⟩
  · unfold lin
    rw [← add_assoc, ← map_add, show a+b = 2^k*x by exact decompose ha,
      show d = 2^k*y by exact decompose hd, map_mul, map_mul]
    ring
  have hx : (x : ZMod 2) = u := by
    unfold x
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
    ring
  have hy : (y : ZMod 2) = v := by
    unfold y
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
    ring
  rw [map_add, map_mul, red_C, red_C, red_X, hx, hy]

lemma linear_one (a b d : ℤ) (k : ℕ)
    (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 0) :
    Scale (C a + lin b d) k 1 := by
  simpa using scale_linear a b d k 1 0 (by rw [ha,mul_one]) (by rw [hd,mul_zero])

lemma linear_X (a b d : ℤ) (k : ℕ)
    (ha : (a+b) % (2 * 2^k) = 0) (hd : d % (2 * 2^k) = 2^k) :
    Scale (C a + lin b d) k X := by
  simpa using scale_linear a b d k 0 1 (by rw [ha,mul_zero]) (by rw [hd,mul_one])

lemma linear_add (a b d : ℤ) (k : ℕ)
    (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 2^k) :
    Scale (C a + lin b d) k (1+X) := by
  simpa using scale_linear a b d k 1 1 (by rw [ha,mul_one]) (by rw [hd,mul_one])

lemma nextL (n : ℕ) : L (n+2) = L n + L (n+1) := by
  unfold L
  rw [show n+2+1 = n+1+2 by rfl, nextF (n+1), show n+1+1 = n+2 by rfl, nextF n]
  ring

lemma step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n := by
  unfold w
  let j := 2*n+1
  have hj : L (j+4) = 3 * L (j+2) - L j := by
    rw [show j+4 = j+2+2 by rfl, nextL (j+2), show j+2+1 = j+1+2 by rfl, nextL (j+1),
      show j+1+1 = j+2 by rfl, nextL j]
    ring
  rw [show 2 * (n+2) + 1 = j+4 by unfold j; omega,
    show 2 * (n+1) + 1 = j+2 by unfold j; omega, hj, pow_add, pow_succ (-1 : ℤ) n]
  unfold j
  ring

theorem w_groups (e : ℕ) :
    (w (3*e+1)) % 16 = 12 ∧
    ((w (3*e)) % 8 = 1 ∧ (w (3*e+2)) % 8 = 3 ∨
     (w (3*e)) % 8 = 3 ∧ (w (3*e+2)) % 8 = 1) := by
  induction e with
  | zero => decide
  | succ e ih =>
    have a := step_w (3*e+1)
    have b := step_w (3*e+2)
    have c := step_w (3*e+3)
    change w (3*e+3) = -3 * w (3*e+2) - w (3*e+1) at a
    change w (3*e+4) = -3 * w (3*e+3) - w (3*e+2) at b
    change w (3*e+5) = -3 * w (3*e+4) - w (3*e+3) at c
    rw [show 3 * (e+1) = 3*e+3 by omega]
    change w (3*e+4) % 16 = 12 ∧
      (w (3*e+3) % 8 = 1 ∧ w (3*e+5) % 8 = 3 ∨
       w (3*e+3) % 8 = 3 ∧ w (3*e+5) % 8 = 1)
    rcases ih with ⟨h₁,h₂|h₂⟩ <;> omega

def Blocks (z : ℤ[X]) (k : ℕ) (R : (ZMod 2)[X]) : Prop :=
  ∀ a b c : ℤ, a%8=1 → b%16=12 → c%8=3 →
    Scale ((C a + z)*(C b + z)*(C c + z)) k R

lemma Blocks.scale {z : ℤ[X]} {k : ℕ} {R : (ZMod 2)[X]}
    (h : Blocks z k R) (e : ℕ) : Scale (M (3*e) z) (k*e) (R^e) := by
  induction e with
  | zero => exact ⟨1, by simp [M], by simp⟩
  | succ e ih =>
    obtain ⟨hb, hcases⟩ := w_groups e
    have half : Scale ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) *
        (C (w (3*e+2)) + z)) k R := by
      rcases hcases with ⟨ha,hc⟩ | ⟨hc,ha⟩
      · exact h _ _ _ ha hb hc
      rw [show (C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z) =
        (C (w (3*e+2)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e)) + z) by ring]
      exact h _ _ _ ha hb hc
    rw [Nat.mul_succ k, pow_succ, show M (3*(e+1)) z = M (3*e) z *
        ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z)) by
      rw [show 3*(e+1) = 3*e+1+1+1 by omega]
      simp only [M, prod_range_succ]
      ring]
    exact ih.mul half


lemma block_zero_class : Blocks (lin 0 1) 0 (X * (1+X)^2) := by
  intro a b c ha hb hc
  have h := ((linear_add a 0 1 0 (by norm_num; omega) (by decide)).mul
    (linear_X b 0 1 0 (by norm_num; omega) (by decide))).mul
    (linear_add c 0 1 0 (by norm_num; omega) (by decide))
  convert h using 1
  ring

lemma block_four_plus : Blocks (lin 4 8) 3 (X) := by
  intro a b c ha hb hc
  have h := ((linear_one a 4 8 0 (by norm_num; omega) (by decide)).mul
    (linear_X b 4 8 3 (by norm_num; omega) (by decide))).mul
    (linear_one c 4 8 0 (by norm_num; omega) (by decide))
  simpa using h

lemma block_four_minus : Blocks (lin (-4) (-8)) 3 (1+X) := by
  intro a b c ha hb hc
  have h := ((linear_one a (-4) (-8) 0 (by norm_num; omega) (by decide)).mul
    (linear_add b (-4) (-8) 3 (by norm_num; omega) (by decide))).mul
    (linear_one c (-4) (-8) 0 (by norm_num; omega) (by decide))
  simpa using h

lemma block_one_plus : Blocks (lin 1 4) 3 (1+X) := by
  intro a b c ha hb hc
  have h := ((linear_one a 1 4 1 (by norm_num; omega) (by decide)).mul
    (linear_one b 1 4 0 (by norm_num; omega) (by decide))).mul
    (linear_add c 1 4 2 (by norm_num; omega) (by decide))
  simpa using h

lemma block_one_minus : Blocks (lin (-1) (-4)) 3 (X) := by
  intro a b c ha hb hc
  have h := ((linear_X a (-1) (-4) 2 (by norm_num; omega) (by decide)).mul
    (linear_one b (-1) (-4) 0 (by norm_num; omega) (by decide))).mul
    (linear_one c (-1) (-4) 1 (by norm_num; omega) (by decide))
  simpa using h


lemma red_zero_dvd {u : ℤ[X]} (hu : red u = 0) : C (2 : ℤ) ∣ u := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have hi : ((u.coeff i : ℤ) : ZMod 2) = 0 := by rw [← red_coeff, hu, coeff_zero]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

lemma Scale.cancel {u : ℤ[X]} (h : Scale (2*u) (k+1) a) : Scale u k a := by
  obtain ⟨v, hv, hr⟩ := h
  refine ⟨v, ?_, hr⟩
  apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
  rw [hv, pow_succ', map_mul, map_ofNat, mul_assoc]

lemma Scale.remove_comp {u b : ℤ[X]} (hb : (red b).natDegree ≠ 0)
    (h : Scale (u.comp b) k 1) : Scale u k 1 := by
  induction k generalizing u with
  | zero =>
    have hr := h.zero
    rw [red_comp] at hr
    refine ⟨u, by simp, comp_injective hb ?_⟩
    rw [hr, one_comp]
  | succ k ih =>
    have hr : red u = 0 := by
      apply comp_injective hb
      obtain ⟨v, h, _⟩ := h
      rw [← red_comp, h, map_mul, red_C, Int.cast_pow, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : k+1 ≠ 0),
        C_0, zero_mul, zero_comp]
    obtain ⟨v, hv⟩ := red_zero_dvd hr
    rw [hv, mul_comp, C_comp, map_ofNat] at h
    obtain ⟨w, hw, hw'⟩ := ih h.cancel
    refine ⟨w, ?_, hw'⟩
    rw [hv, hw, pow_succ', map_mul, mul_assoc]

lemma frob_sum (r : ℕ) :
    ((X : (ZMod 2)[X]) ^ (2 ^ r)) ^ 2 + ((1+X) ^ (2 ^ r)) ^ 2 = 1 := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, CharTwo.add_sq, one_pow]
    rw [add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  | succ r ih =>
    rw [pow_succ (2 : ℕ) r, pow_mul, pow_mul (1 + X : (ZMod 2)[X]) (2 ^ r) 2, ← CharTwo.add_sq, ih, one_pow]

lemma Scale.products {r : ℕ} {z : ℤ[X]} {R S : (ZMod 2)[X]}
    (hp : Blocks z 3 R) (hm : Blocks (-z) 3 S)
    (he : (R ^ (2 ^ r)) ^ 2 + (S ^ (2 ^ r)) ^ 2 = 1) :
    Scale ((Phi (Q (3 * 2^r))).comp (z^2)) (6*2^r-1) 1 := by
  have h := (hp.scale (2^r)).square.add (hm.scale (2^r)).square
  rw [← norm_products, he,
    show 2*(3*2^r) = 6*2^r-1+1 by have := Nat.two_pow_pos r; omega] at h
  exact h.cancel

lemma nonconstant_quadratic (d : ℤ) : (red (X+C d*X^2)).natDegree ≠ 0 := by
  intro h
  have he := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) (eq_C_of_natDegree_eq_zero h)
  simp [red_X, coeff_add, coeff_X_pow] at he

theorem first_scale (r : ℕ) :
    Scale ((Phi (Q (3 * 2^r))).comp (lin 16 (2^6))) (6*2^r-1) 1 := by
  have hminus : Blocks (-(lin 4 8)) 3 (1+X) := by
    rw [show -(lin 4 8) = lin (-4) (-8) by simp [lin, add_comm]]
    exact block_four_minus
  have h := Scale.products block_four_plus hminus (frob_sum r)
  apply Scale.remove_comp (nonconstant_quadratic 1)
  rw [comp_assoc, show (lin 16 (2^6)).comp (X+C 1*X^2) = (lin 4 8)^2 by
    simp only [lin, add_comp, mul_comp, X_comp, C_comp]
    norm_num
    ring]
  exact h

theorem second_scale (r : ℕ) :
    Scale ((Phi (Q (3 * 2^r))).comp (lin 1 (2^3))) (6*2^r-1) 1 := by
  have hminus : Blocks (-(lin 1 4)) 3 X := by
    rw [show -(lin 1 4) = lin (-1) (-4) by simp [lin, add_comm]]
    exact block_one_minus
  have h := Scale.products block_one_plus hminus ((add_comm _ _).trans (frob_sum r))
  apply Scale.remove_comp (nonconstant_quadratic 2)
  rw [comp_assoc, show (lin 1 (2^3)).comp (X+C 2*X^2) = (lin 1 4)^2 by
    simp only [lin, add_comp, mul_comp, X_comp, C_comp]
    norm_num
    ring]
  exact h

theorem mod_two (e : ℕ) :
    red (Phi (Q (3*e))) = X^e * (X+1)^(2*e) := by
  have h := block_zero_class.scale e
  rw [Nat.zero_mul, show lin 0 1 = X by simp [lin]] at h
  rw [red_phi, red_Q, h.zero, mul_pow, pow_mul, add_comm 1]

end FibRoot.Triples
