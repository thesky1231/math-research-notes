import FibResidues
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducibility in the family of half-degrees 3 * 2^r

The two scalings force one integer factor to be odd at both test
points. Reduction modulo two then makes that factor a unit.
-/

namespace FibRoot.Triples

open Polynomial Finset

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

private lemma unit_of_both {e : ℕ} {f g : ℤ[X]} (h : Q (3*e) = f * g)
    (h₁ : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
    (h₂ : (((Phi f).eval 16 : ℤ) : ZMod 2) ≠ 0) : IsUnit f := by
  rw [← red_eval, red_phi, Int.cast_one] at h₁
  rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = 0 by decide] at h₂
  have hX : IsCoprime (red f) X := by simpa using coprime_linear _ 0 h₂
  have hY : IsCoprime (red f) (X+1) := by
    simpa only [C_1, CharTwo.sub_eq_add] using coprime_linear _ 1 h₁
  have hd : red f ∣ X^e * (X+1)^(2*e) := by
    rw [← mod_two, red_phi, h, map_mul]
    exact dvd_mul_right _ _
  exact unit_of_red_unit h ((hX.pow_right.mul_right hY.pow_right).isUnit_of_dvd hd)

/-- The half-degree Dickson polynomial is irreducible over the integers
for each half-degree three times a power of two. -/
theorem irreducible_Q (r : ℕ) : Irreducible (Q (3 * 2^r)) := by
  have hm : 2 ≤ 3 * 2^r := by have := Nat.two_pow_pos r; omega
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [(Q_monic _).2]; omega), ?_⟩
  intro f g h
  have he : Phi (Q (3*2^r)) = Phi f * Phi g := by rw [h,phi_mul]
  have h' : Q (3*2^r) = g * f := by rw [h,mul_comm]
  by_cases h₁ : (((Phi f).eval 1 : ℤ) : ZMod 2) = 0
  · have hg₁ := fun hg => separate_at_one r he ⟨h₁,hg⟩
    right
    apply unit_of_both h' hg₁
    intro hg₂
    exact not_opposite hm h' hg₁ (fun hf => separate_at_sixteen r he ⟨hf,hg₂⟩)
  left
  apply unit_of_both h h₁
  intro hf
  exact not_opposite hm h h₁ (fun hg => separate_at_sixteen r he ⟨hf,hg⟩)

/-- Gauss's lemma gives irreducibility over the rationals. -/
theorem irreducible_Q_rat (r : ℕ) :
    Irreducible ((Q (3*2^r)).map (Int.castRingHom ℚ)) := by
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (Q_monic _).1.isPrimitive).mp
    (irreducible_Q r)

end FibRoot.Triples
