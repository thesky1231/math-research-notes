import FibResidues
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Separating the two obstructions for arbitrary half-degrees

E is the number of even signed Lucas values. O is the number of odd
ones. The argument at 16 works without any restrictions on the odd
group once E is a power of two, including half-degrees 3E-1 and 3E+1.
-/

namespace FibRoot.Triples

open Polynomial Finset

def evenCount (m : ℕ) : ℕ := (m + 1) / 3
def oddCount (m : ℕ) : ℕ := m - evenCount m

lemma extra (a : ℕ) : w (3*a) % 2 = 1 ∧ w (3*a+1) % 16 = 12 := by
  obtain ⟨h, h'⟩ := w_groups a
  omega

lemma residual_cases (m : ℕ) :
    ∃ a : ℕ, m = 3*a ∨ m = 3*a + 1 ∨ m = 3*a + 2 := by
  exact ⟨m/3, by omega⟩

lemma M_succ (m : ℕ) (z : ℤ[X]) :
    M (m+1) z = M m z * (C (w m) + z) := by
  simp [M,prod_range_succ]

private lemma cast_mod_two {x : ℤ} {a : ℕ} (h : x % 2 = a) :
    (x : ZMod 2) = a := by
  have hd : (2 : ℤ) ∣ x - a := ⟨x/2, by omega⟩
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  rw [Int.cast_sub,Int.cast_natCast] at hx
  exact sub_eq_zero.mp hx

theorem mod_two_all (m : ℕ) :
    red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m) := by
  obtain ⟨a,h⟩ := residual_cases m
  obtain ⟨ho,he⟩ := extra a
  have hx : (w (3*a) : ZMod 2) = 1 := by
    simpa using cast_mod_two (a := 1) (x := w (3*a)) (by omega)
  have hy : (w (3*a+1) : ZMod 2) = 0 := by
    simpa using cast_mod_two (a := 0) (x := w (3*a+1)) (by omega)
  have hz := mod_two a
  rw [red_phi, red_Q] at hz ⊢
  rcases h with rfl | rfl | rfl
  · rw [show evenCount (3*a) = a by unfold evenCount; omega,
      show oddCount (3*a) = 2*a by unfold oddCount evenCount; omega]
    exact hz
  · rw [M_succ, map_mul, hz, map_add, red_C, hx, C_1, red_X,
      show evenCount (3*a+1) = a by unfold evenCount; omega,
      show oddCount (3*a+1) = 2*a+1 by unfold oddCount evenCount; omega]
    ring
  rw [M_succ (3*a+1), M_succ (3*a), map_mul, map_mul, hz, map_add, map_add,
    red_C, red_C, hx, hy, C_0, C_1, red_X,
    show evenCount (3*a+2) = a+1 by unfold evenCount; omega,
    show oddCount (3*a+2) = 2*a+1 by unfold oddCount evenCount; omega]
  ring

private lemma extend_block {z : ℤ[X]} {R : (ZMod 2)[X]}
    (base : Blocks z 3 R)
    (odd : ∀ x : ℤ, x%2 = 1 → Scale (C x+z) 0 1)
    (even : ∀ x : ℤ, x%16 = 12 → Scale (C x+z) 3 R)
    (m : ℕ) :
    Scale (M m z) (3*evenCount m) (R^(evenCount m)) := by
  obtain ⟨a,h⟩ := residual_cases m
  obtain ⟨ho,he⟩ := extra a
  have h₁ := base.scale a
  have h₂ := h₁.mul (odd _ ho)
  rw [Nat.add_zero, mul_one, ← M_succ] at h₂
  have h₃ := h₂.mul (even _ he)
  rw [← Nat.mul_succ, ← pow_succ, ← M_succ] at h₃
  rcases h with rfl | rfl | rfl
  · rw [show evenCount (3*a) = a by unfold evenCount; omega]
    exact h₁
  · rw [show evenCount (3*a+1) = a by unfold evenCount; omega]
    exact h₂
  rw [show evenCount (3*a+2) = a+1 by unfold evenCount; omega]
  exact h₃

theorem first_scale_all (m r : ℕ) (he : evenCount m = 2^r) :
    Scale ((Phi (Q m)).comp (lin 16 (2^6))) (6*2^r-1) 1 := by
  have hp := extend_block block_four_plus
    (fun x h => linear_one x 4 8 0 (by norm_num; omega) (by decide))
    (fun x h => linear_X x 4 8 3 (by norm_num; omega) (by decide)) m
  have hn := extend_block block_four_minus
    (fun x h => linear_one x (-4) (-8) 0 (by norm_num; omega) (by decide))
    (fun x h => linear_add x (-4) (-8) 3 (by norm_num; omega) (by decide)) m
  rw [he] at hp hn
  rw [show lin (-4) (-8) = -(lin 4 8) by simp [lin,add_comm]] at hn
  have h := hp.square.add hn.square
  rw [← norm_products, frob_sum,
    show 2*(3*2^r) = 6*2^r-1+1 by have := Nat.two_pow_pos r; omega] at h
  apply Scale.remove_comp (nonconstant_quadratic 1)
  rw [comp_assoc, show (lin 16 (2^6)).comp (X+C 1*X^2) = (lin 4 8)^2 by
    simp only [lin, add_comp, mul_comp, X_comp, C_comp]
    norm_num
    ring]
  exact h.cancel

lemma even_at_zero_all (m : ℕ) :
    (red ((Phi (Q m)).comp (C 16+X))).coeff (evenCount m) ≠ 0 := by
  rw [red_comp, mod_two_all, map_add, red_C, red_X,
    show ((16 : ℤ) : ZMod 2) = 0 by decide, C_0, zero_add, comp_X]
  have h := coeff_X_pow_mul (((X : (ZMod 2)[X])+1)^(oddCount m)) (evenCount m) 0
  rw [zero_add, coeff_zero_eq_eval_zero ((X+1)^(oddCount m))] at h
  rw [h]
  simp

private lemma coprime_linear (p : (ZMod 2)[X]) (x : ZMod 2) (h : p.eval x ≠ 0) :
    IsCoprime p (X-C x) := by
  have hv : p.eval x = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
  have hd : X-C x ∣ p-1 := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, hv]
  obtain ⟨q,hq⟩ := hd
  exact ⟨1, -q, by linear_combination hq⟩

private lemma unit_of_red_unit {n : ℕ} {f g : ℤ[X]} (h : Q n = f * g)
    (hu : IsUnit (red f)) : IsUnit f := by
  have hm := (Q_monic n).1
  have hn : f * g ≠ 0 := h ▸ hm.ne_zero
  have hn' : red f * red g ≠ 0 := by
    rw [← map_mul, ← h]
    exact (hm.map (Int.castRingHom (ZMod 2))).ne_zero
  have he : (red (Q n)).natDegree = (Q n).natDegree :=
    hm.natDegree_map (Int.castRingHom (ZMod 2))
  rw [h, map_mul, natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_eq_zero_of_isUnit hu, zero_add] at he
  have hd : (red g).natDegree ≤ g.natDegree := natDegree_map_le
  by_contra hnu
  have hpos := natDegree_pos_of_not_isUnit_of_dvd_monic hm hnu (show f ∣ Q n from ⟨g,h⟩)
  omega

private lemma unit_of_both_all {e : ℕ} {f g : ℤ[X]} (h : Q e = f * g)
    (h₁ : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
    (h₂ : (((Phi f).eval 16 : ℤ) : ZMod 2) ≠ 0) : IsUnit f := by
  rw [← red_eval, red_phi, Int.cast_one] at h₁
  rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = 0 by decide] at h₂
  have hX : IsCoprime (red f) X := by simpa using coprime_linear _ 0 h₂
  have hY : IsCoprime (red f) (X+1) := by
    simpa only [C_1, CharTwo.sub_eq_add] using coprime_linear _ 1 h₁
  have hd : red f ∣ X^(evenCount e) * (X+1)^(oddCount e) := by
    rw [← mod_two_all, red_phi, h, map_mul]
    exact dvd_mul_right _ _
  exact unit_of_red_unit h ((hX.pow_right.mul_right hY.pow_right).isUnit_of_dvd hd)

lemma test_zero (f : ℤ[X]) :
    (((Phi f).eval 16 : ℤ) : ZMod 2) = 0 ↔ f.eval 0 % 2 = 0 := by
  rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) by decide,
    red_eval f 0, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 0 ↔ f.eval 0 % 2 = 0)

lemma test_one (f : ℤ[X]) :
    (((Phi f).eval 1 : ℤ) : ZMod 2) = 0 ↔ f.eval 1 % 2 = 0 := by
  rw [← red_eval, red_phi, red_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 1 ↔ f.eval 1 % 2 = 0)

variable {m : ℕ} {f g : ℤ[X]}

lemma no_common_zero (r : ℕ) (he : evenCount m = 2^r) (hfg : Q m = f*g) :
    ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) := by
  have hs := first_scale_all m r he
  have hd := even_at_zero_all m
  rw [hfg, phi_mul] at hs hd
  rw [he] at hd
  rw [← test_zero, ← test_zero]
  exact factor_separation (d := 6) (h := 2^r) (by have := Nat.two_pow_pos r; omega) hs hd

lemma no_common_one (r : ℕ) (he : oddCount m = 2^r) (hm : 10 < m) (hfg : Q m = f*g) :
    ¬ (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0) := by
  unfold oddCount evenCount at he
  cases r with
  | zero => rw [pow_zero] at he; omega
  | succ r =>
    rw [pow_succ] at he
    have h : m = 3 * 2^r := by omega
    rw [h] at hfg
    rw [← test_one, ← test_one]
    exact separate_at_one r (by rw [hfg, phi_mul])

theorem common_root (hm : 2 ≤ m) (h : Q m = f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
    (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) ∨
    (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0) := by
  rw [← test_zero f, ← test_zero g, ← test_one f, ← test_one g]
  have h' : Q m = g*f := by rw [h, mul_comm]
  by_contra hbad
  have h₁ := not_or.mp hbad
  by_cases ho : (((Phi f).eval 1 : ℤ) : ZMod 2) = 0
  · have hg₁ := fun hg => h₁.2 ⟨ho, hg⟩
    apply not_isUnit_of_natDegree_pos g (by omega)
    apply unit_of_both_all h' hg₁
    intro hg₂
    exact not_opposite hm h' hg₁ (fun hf => h₁.1 ⟨hf,hg₂⟩)
  apply not_isUnit_of_natDegree_pos f (by omega)
  apply unit_of_both_all h ho
  intro he
  exact not_opposite hm h ho (fun hg => h₁.1 ⟨he,hg⟩)

theorem factor_alternatives (hm : 10 < m) (h : Q m = f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
    ((∀ r : ℕ, evenCount m ≠ 2^r) ∧ f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) ∨
    ((∀ r : ℕ, oddCount m ≠ 2^r) ∧ f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0 ∧
      ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) := by
  by_cases h₀ : f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0
  · exact Or.inl ⟨fun r he => no_common_zero r he h h₀,h₀⟩
  have h₁ := (common_root (by omega) h hf hg).resolve_left h₀
  exact Or.inr ⟨fun r he => no_common_one r he hm h h₁, h₁.1, h₁.2, h₀⟩

end FibRoot.Triples
