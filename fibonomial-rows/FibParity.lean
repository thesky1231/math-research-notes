import FibEvenModel

/-!
# The parity of both norm evaluations

A third Lucas identity permits the test at 11² as well as 1² and 4².
All three arguments are congruent modulo 5.
-/

namespace FibRoot.Triples.Gap

open Finset Polynomial

lemma third_identity (j : ℕ) :
    w j + 11 = (-1)^j * ((3 * F (j+1) - 4 * F j) * L (j+3)) := by
  have hl : L (2*j+1) + 11 * (-1)^j =
      (3 * F (j+1) - 4 * F j) * L (j+3) := by
    unfold L
    rw [two_mul j, show j+j+1+1 = j+j+2 by rfl, addF' j j, addF j j,
      show j+3+1 = j+2+2 by rfl, nextF (j+2), show j+2+1=j+3 by rfl,
      show j+3=j+1+2 by rfl, nextF (j+1), show j+1+1=j+2 by rfl, nextF j,
      ← cassini]
    ring
  rw [← hl]
  unfold w
  linear_combination -11 * sign_square j

lemma previous_two (j : ℕ) : 3 * F (j + 2 + 1) - 4 * F (j + 2) = L j := by
  unfold L
  rw [show j+2+1=j+1+2 by rfl, nextF (j+1), show j+1+1=j+2 by rfl, nextF j]
  ring

lemma third_collision {p : ℕ} [Fact p.Prime] (k : ℕ) (h : (w k : ZMod p)+11=0) :
    ∃ j, (L j : ZMod p) = 0 := by
  have hs : ((w k + 11 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_add, Int.cast_ofNat]
    exact h
  rw [third_identity, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hs
  obtain h₁ | h₂ := mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  · match k with
    | 0 =>
      refine ⟨2,?_⟩
      rw [show 3 * F (0+1) - 4 * F 0 = L 2 by decide] at h₁
      exact h₁
    | 1 =>
      rw [show 3 * F (1+1) - 4 * F 1 = -1 by decide] at h₁
      simp at h₁
    | j+2 =>
      rw [previous_two] at h₁
      exact ⟨j,h₁⟩
  exact ⟨k+3,h₂⟩

variable {m : ℕ} {f g : ℤ[X]}

lemma support_three (hm : 10 < m) (hfg : Q m = f*g)
    {v : ℤ} (hv : v = 1 ∨ v = -4 ∨ v = 11) {p : ℕ} [Fact p.Prime]
    (hp : (((Phi f).eval (v^2) : ℤ) : ZMod p) = 0) :
    ∃ j : ℕ, (L j : ZMod p) = 0 := by
  rcases hv with h | h | rfl
  · exact prime_support (by omega) hfg (Or.inl h) hp
  · exact prime_support (by omega) hfg (Or.inr h) hp
  have hz : M m (-C 11) = 0 := by
    apply prod_eq_zero (mem_range.mpr (by omega : 2 < m))
    rw [show w 2 = 11 by decide, add_neg_cancel]
  have he := norm_products m (C 11)
  rw [hz, zero_pow (by decide : 2 ≠ 0),add_zero] at he
  have hev : 2 * (Phi f).eval (11^2) * (Phi g).eval (11^2) =
      (∏ j ∈ range m, (w j+11))^2 := by
    rw [mul_assoc, ← eval_mul, ← phi_mul, ← hfg]
    simpa only [M,eval_mul,eval_ofNat,eval_comp,eval_pow,eval_C,eval_prod,eval_add]
      using congrArg (Polynomial.eval 0) he
  have h := congrArg (Int.castRingHom (ZMod p)) hev
  simp only [map_mul,map_pow,map_prod,map_add,map_ofNat,Int.coe_castRingHom,
    hp,zero_mul,mul_zero] at h
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero h.symm)
  exact third_collision j hj

lemma strip_twos {x y n : ℤ} {k : ℕ} (h : x^2+y^2 = 2^k*n) :
    ∃ u v : ℤ, n = u^2 + v^2 := by
  induction k generalizing x y with
  | zero => exact ⟨x,y,by simpa using h.symm⟩
  | succ k ih =>
    rw [pow_succ' (2 : ℤ) k,mul_assoc] at h
    have par : ∀ z : ℤ, z^2 % 2 = z % 2 := by
      intro z
      rw [sq,Int.mul_emod]
      rcases (show z%2=0 ∨ z%2=1 by omega) with hz | hz <;> rw [hz] <;> decide
    have hx := par x
    have hy := par y
    have h₁ : 2*((x+y)/2) = x+y := by omega
    have h₂ : 2*((x-y)/2) = x-y := by omega
    apply ih (x := (x+y)/2) (y := (x-y)/2)
    have hb := congrArg (fun t : ℤ => t^2) h₁
    have hc := congrArg (fun t : ℤ => t^2) h₂
    nlinarith

lemma strip_residue (hm : 10 < m) (hfg : Q m = f*g)
    {v : ℤ} (hv : v = 1 ∨ v = -4 ∨ v = 11)
    {k : ℕ} {z : ℤ} (h : (Phi f).eval (v^2) = 2^k*z)
    (ho : (z : ZMod 2) ≠ 0) : (z : ZMod 5)^2 = 1 := by
  obtain ⟨x,y,hxy⟩ := phi_value f v
  obtain ⟨a,b,hab⟩ := strip_twos (hxy.symm.trans h)
  let N := z.toNat
  have hN : (N : ℤ) = z := Int.toNat_of_nonneg (by nlinarith [sq_nonneg a, sq_nonneg b])
  have cast (p : ℕ) : (N : ZMod p) = (z : ZMod p) := by rw [← Int.cast_natCast,hN]
  rw [← cast]
  refine odd_square_residue N ?_ ⟨a,b,hN.trans hab⟩ ?_
  · rw [← ZMod.natCast_eq_zero_iff,cast]
    exact ho
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  apply support_three hm hfg hv
  rw [h,Int.cast_mul,← cast,(ZMod.natCast_eq_zero_iff N p).mpr hd,mul_zero]

lemma equal_mod_five (f : ℤ[X]) {x y : ℤ} (h : (x : ZMod 5) = (y : ZMod 5)) :
    ((f.eval x : ℤ) : ZMod 5) = ((f.eval y : ℤ) : ZMod 5) := by
  have he (t : ℤ) :
      (Polynomial.map (Int.castRingHom (ZMod 5)) f).eval (t : ZMod 5) =
      ((f.eval t : ℤ) : ZMod 5) := eval_map_apply (Int.castRingHom (ZMod 5)) t
  rw [← he, ← he, h]

lemma odd_index_square {u E r : ℕ} (hm : 10 < m) (hfg : Q m = f*g)
    (anchor : EvenSide (Phi f) u E r) :
    (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1 := by
  obtain ⟨_,_,z,hz,ho⟩ := anchor
  have h := strip_residue hm hfg (v := -4) (Or.inr (Or.inl rfl))
    (by simpa only [show (-4 : ℤ)^2 = 16 by decide] using hz :
      (Phi f).eval ((-4)^2) = 2^(6*u)*z) ho
  rw [equal_mod_five (Phi f) (show ((1 : ℤ) : ZMod 5) = ((16 : ℤ) : ZMod 5) by decide),
    hz, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_pow, h, mul_one]
  rw [pow_mul, ← pow_mul, mul_comm u 2, pow_mul, show ((2 : ZMod 5)^6)^2=1 by decide,one_pow]

lemma parity_test (hm : 10 < m) (hfg : Q m = f*g)
    (hs : (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1)
    {v : ℤ} (hv : v = 1 ∨ v = 11)
    {k : ℕ} {z : ℤ} (h : (Phi f).eval (v^2) = 2^k*z)
    (ho : (z : ZMod 2) ≠ 0) : Even k := by
  have h5 := strip_residue hm hfg (v := v) (by tauto) h ho
  have eq : ((1 : ℤ) : ZMod 5) = ((v^2 : ℤ) : ZMod 5) := by
    rcases hv with rfl | rfl <;> decide
  rw [equal_mod_five (Phi f) eq, h, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, mul_pow, h5, mul_one, ← pow_mul, mul_comm k 2, pow_mul] at hs
  rcases Nat.even_or_odd k with hk | hk
  · exact hk
  rw [show (2 : ZMod 5)^2 = -1 by decide, hk.neg_one_pow] at hs
  exact (by decide : (-1 : ZMod 5) ≠ 1) hs |>.elim

end FibRoot.Triples.Gap
