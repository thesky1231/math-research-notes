import FibContents

/-!
# The two odd evaluations cannot be assigned to different factors

A prime divisor of either norm evaluation divides a Lucas number.
Quadratic reciprocity detects each odd sum-of-squares divisor modulo 5.
-/

namespace FibRoot.Triples

open Polynomial Finset

theorem w_mod_five (n : ℕ) : (w n : ZMod 5) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [w0]; decide
  | one => rw [w1]; decide
  | more n ih ih' =>
    rw [step_w, Int.cast_sub, Int.cast_mul, ih', ih]
    decide

lemma norm_value (m : ℕ) (hm : 2 ≤ m) (v : ℤ) (hv : v = 1 ∨ v = -4) :
    2 * (Phi (Q m)).eval (v^2) = (∏ j ∈ range m, (w j+v))^2 := by
  have hz : M m (-C v) = 0 := by
    rcases hv with rfl | rfl
    · exact prod_eq_zero (mem_range.mpr (by omega : 0 < m)) (by rw [w0, add_neg_cancel])
    exact prod_eq_zero (mem_range.mpr (by omega : 1 < m)) (by rw [w1, add_neg_cancel])
  have he := norm_products m (C v)
  rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  have h := congrArg (Polynomial.eval 0) he
  simpa only [M, eval_mul, eval_ofNat, eval_comp, eval_pow, eval_C, eval_prod, eval_add] using h

lemma norm_mod_five (m : ℕ) (hm : 2 ≤ m) :
    (((Phi (Q m)).eval 1 : ℤ) : ZMod 5)^2 = 4 := by
  have he := norm_value m hm 1 (Or.inl rfl)
  rw [one_pow] at he
  have h := congrArg (Int.castRingHom (ZMod 5)) he
  simp only [map_mul, map_pow, map_prod, map_add, map_one, map_ofNat,
    Int.coe_castRingHom, w_mod_five, prod_const, card_range] at h
  have hpow := congrArg (fun x : ZMod 5 => x^2) h
  have hw : ((((1 : ZMod 5)+1)^m)^2)^2 = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm m (2*2), pow_mul]
    rw [show ((1 : ZMod 5)+1)^(2*2) = 1 by decide, one_pow]
  rw [mul_pow, hw] at hpow
  exact (show ∀ x : ZMod 5, 2^2*x^2=1 → x^2=4 by decide) _ hpow

/-- Every odd sum of squares supported on prime divisors of Lucas
numbers has square 1 modulo 5. -/
lemma odd_square_residue (N : ℕ) (hOdd : ¬ 2 ∣ N)
    (hxy : ∃ x y : ℤ, (N : ℤ) = x^2+y^2)
    (prime_factor : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j, (L j : ZMod p) = 0) :
    (N : ZMod 5)^2 = 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hOdd (dvd_zero _))
    by_cases all : ∀ p : ℕ, p.Prime → p ∣ N → (p : ZMod 5)^2 = 1
    · exact from_prime_factors N hpos all
    push Not at all
    obtain ⟨p, hp, hd, bad⟩ := all
    let : Fact p.Prime := ⟨hp⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hne : p ≠ 2 := by rintro rfl; exact hOdd hd
    have hL := prime_factor p hp hd
    have h5 : p ≠ 5 := by
      rintro rfl
      obtain ⟨j,hj⟩ := hL
      exact at_five j hj
    obtain ⟨x,y,he⟩ := hxy
    have hz : (x : ZMod p)^2+(y : ZMod p)^2=0 := by
      have hu := (ZMod.natCast_eq_zero_iff N p).mpr hd
      rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_pow, Int.cast_pow] at hu
      exact hu
    have hy : (y : ZMod p)=0 := by
      by_contra hn
      apply bad
      apply good_prime hne (r := (x : ZMod p) / y) _ hL
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
      linear_combination hz
    have hx : (x : ZMod p)=0 := by
      rw [hy, zero_pow (by decide : 2≠0),add_zero] at hz
      exact eq_zero_of_pow_eq_zero hz
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    let K := (u^2+v^2).toNat
    have hK : (K : ℤ) = u^2+v^2 := Int.toNat_of_nonneg (by nlinarith)
    have eq : N = p^2*K := by
      have h : (N : ℤ) = (p : ℤ)^2*K := by rw [he,hu,hv,hK];ring
      exact_mod_cast h
    have hk : 0 < K := Nat.pos_of_ne_zero (by intro hk; rw [eq,hk,mul_zero] at hpos;omega)
    have hsmall : K < N := by
      rw [eq]
      have hp' : 1 < p^2 := by nlinarith [hp.two_le]
      nlinarith
    have hkN : K ∣ N := by rw [eq]; exact dvd_mul_left _ _
    have hind := ih K hsmall (fun h => hOdd (dvd_trans h hkN)) ⟨u,v,hK⟩
      (fun t ht hd => prime_factor t ht (dvd_trans hd hkN))
    have hp4 : ((p : ZMod 5)^2)^2=1 :=
      (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _
        (ZMod.prime_ne_zero 5 p h5.symm)
    rw [eq, Nat.cast_mul, Nat.cast_pow, mul_pow, hp4, hind, one_mul]


variable {m : ℕ} {f g : ℤ[X]}

lemma prime_support (hm : 2 ≤ m) (hfg : Q m = f*g)
    {v : ℤ} (hv : v = 1 ∨ v = -4) {p : ℕ} [Fact p.Prime]
    (hp : (((Phi f).eval (v^2) : ℤ) : ZMod p) = 0) :
    ∃ j : ℕ, (L j : ZMod p) = 0 := by
  have he := norm_value m hm v hv
  rw [hfg, phi_mul, eval_mul] at he
  have h := congrArg (Int.castRingHom (ZMod p)) he
  simp only [map_mul, map_pow, map_prod, map_add, map_ofNat,
    Int.coe_castRingHom, hp, zero_mul, mul_zero] at h
  obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero h.symm)
  exact lucas_collision hv j hj

lemma odd_factor_residue (hm : 2 ≤ m) (hfg : Q m = f*g) {v : ℤ}
    (hv : v = 1 ∨ v = -4) (ho : (((Phi f).eval (v^2) : ℤ) : ZMod 2) ≠ 0) :
    (((Phi f).eval (v^2) : ℤ) : ZMod 5)^2 = 1 := by
  obtain ⟨x, y, he⟩ := phi_value f v
  let N := ((Phi f).eval (v^2)).toNat
  have hN : (N : ℤ) = (Phi f).eval (v^2) := by
    apply Int.toNat_of_nonneg
    rw [he]
    nlinarith
  have hcast (p : ℕ) : (N : ZMod p) = (((Phi f).eval (v^2) : ℤ) : ZMod p) := by
    rw [← Int.cast_natCast, hN]
  rw [← hcast]
  refine odd_square_residue N ?_ ⟨x,y,hN.trans he⟩ ?_
  · rw [← ZMod.natCast_eq_zero_iff, hcast]
    exact ho
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  apply prime_support hm hfg hv
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  exact hd

lemma not_opposite (hm : 2 ≤ m) (hfg : Q m = f*g)
    (hf : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
    (hg : (((Phi g).eval 16 : ℤ) : ZMod 2) ≠ 0) : False := by
  have ef : (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1 := by
    simpa only [one_pow] using odd_factor_residue hm hfg (v := 1) (Or.inl rfl)
      (by simpa only [one_pow] using hf)
  have hg' : Q m = g*f := by rw [hfg, mul_comm]
  have eg : (((Phi g).eval 16 : ℤ) : ZMod 5)^2 = 1 := by
    simpa only [show (-4 : ℤ)^2 = 16 by decide] using
      odd_factor_residue hm hg' (v := -4) (Or.inr rfl)
        (by simpa only [show (-4 : ℤ)^2 = 16 by decide] using hg)
  have hcast (x : ℤ) :
      (Polynomial.map (Int.castRingHom (ZMod 5)) (Phi g)).eval (x : ZMod 5) =
      (((Phi g).eval x : ℤ) : ZMod 5) := eval_map_apply (Int.castRingHom (ZMod 5)) x
  rw [← hcast, show ((16 : ℤ) : ZMod 5) = ((1 : ℤ) : ZMod 5) by decide, hcast] at eg
  have h := norm_mod_five m hm
  rw [hfg, phi_mul, eval_mul, Int.cast_mul, mul_pow, ef, eg, one_mul] at h
  exact (by decide : (1 : ZMod 5) ≠ 4) h

end FibRoot.Triples
