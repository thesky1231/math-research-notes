import FibLocal

/-!
# Orientation from the even Lucas class
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

private lemma normalized_blocks {z : ℤ[X]} {R : (ZMod 2)[X]}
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


lemma even_model (m : ℕ) (hm : 10 < m) :
    ∃ H A B : ℤ[X],
      (Phi (Q m)).comp (lin 16 (2^6)) = C ((2 : ℤ)^(6*evenCount m-1)) * H ∧
      H.comp (X+X^2) = A^2+B^2 ∧ red A = X^(evenCount m) ∧
      red B = (1+X)^(evenCount m) := by
  have hp := normalized_blocks block_four_plus
    (fun x h => linear_one x 4 8 0 (by norm_num; omega) (by decide))
    (fun x h => linear_X x 4 8 3 (by norm_num; omega) (by decide)) m
  have hn := normalized_blocks block_four_minus
    (fun x h => linear_one x (-4) (-8) 0 (by norm_num; omega) (by decide))
    (fun x h => linear_add x (-4) (-8) 3 (by norm_num; omega) (by decide)) m
  rw [show lin (-4) (-8) = -(lin 4 8) by simp [lin,add_comm]] at hn
  obtain ⟨A,ha,ha'⟩ := hp
  obtain ⟨B,hb,hb'⟩ := hn
  let e := evenCount m
  have he : 0 < e := by unfold e evenCount; omega
  have hc : (C ((2 : ℤ)^(3*e)))^2 = 2*C ((2 : ℤ)^(6*e-1)) := by
    rw [← map_pow, ← pow_mul, show 3*e*2 = (6*e-1)+1 by omega, pow_succ', map_mul, map_ofNat]
  have hs : (lin 16 (2^6)).comp (X+X^2) = (lin 4 8)^2 := by
    simp only [lin,add_comp,mul_comp,C_comp,X_comp]
    norm_num
    ring
  have hh : ((Phi (Q m)).comp (lin 16 (2^6))).comp (X+X^2) =
      C ((2 : ℤ)^(6*e-1)) * (A^2+B^2) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [comp_assoc,hs,norm_products,ha,hb,mul_pow,mul_pow]
    unfold e at hc ⊢
    rw [hc]
    ring
  obtain ⟨H,hH,hcomp⟩ := pullback_scaling (by rw [map_add,map_pow,red_X]; exact S_degree) hh
  exact ⟨H,A,B,hH,hcomp,ha',hb'⟩

lemma even_nonzero {H A B : ℤ[X]} {E : ℕ} (he : 0 < E)
    (h : H.comp (X+X^2) = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E) :
    (red H).eval 0 ≠ 0 := by
  have hred := congrArg red h
  rw [red_comp,map_add,map_pow,red_X,map_add,map_pow,map_pow,ha,hb] at hred
  have hh := congrArg (Polynomial.eval 0) hred
  simp [he.ne'] at hh
  rw [hh]
  exact one_ne_zero

def EvenSide (F : ℤ[X]) (u E r : ℕ) : Prop :=
  2 * 2^r ∣ u ∧ u < E ∧
    ∃ z : ℤ, F.eval 16 = 2^(6*u) * z ∧ (z : ZMod 2) ≠ 0

private lemma full_even {F U V A B : ℤ[X]} {u v E r : ℕ}
    (hu : red F = X^u*(X+1)^v) (hlt : u < E) (he : 2^r ∣ E)
    (hs : F.comp (lin 16 (2^6)) = C ((2 : ℤ)^(6*u)) * U)
    (h : U.comp (X+X^2) * V.comp (X+X^2) = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E)
    (hn : (red U).eval 0 ≠ 0) : EvenSide F u E r := by
  have hn' : red U ≠ 0 := by intro hz; exact hn (by rw [hz,eval_zero])
  obtain ⟨_,le,ge⟩ := scaled_degree hs hn' (even_coeff hu)
  have hd : (red U).natDegree = u := by have := ge rfl; omega
  have hdvd := normalized_degree_dvd h ha hb (by omega) he
  rw [hd] at hdvd
  refine ⟨hdvd,hlt,U.eval 0,?_,?_⟩
  · have hh := congrArg (Polynomial.eval 0) hs
    simpa [lin] using hh
  rw [← red_eval,Int.cast_zero]
  exact hn

theorem orient_even {F G : ℤ[X]} {m u v i j r : ℕ} (hm : 10 < m)
    (hfg : Phi (Q m) = F*G) (hE : 2^r ∣ evenCount m)
    (hu : red F = X^u*(X+1)^v) (hi : red G = X^i*(X+1)^j)
    (hee : u+i=evenCount m) :
    EvenSide F u (evenCount m) r ∨ EvenSide G i (evenCount m) r := by
  obtain ⟨H,A,B,hH,h,ha,hb⟩ := even_model m hm
  rw [hfg,mul_comp] at hH
  obtain ⟨b,c,U,V,hbc,hU,hV,hUV⟩ := split_scaling hH
  have hz := even_nonzero (E := evenCount m) (by unfold evenCount; omega) h ha hb
  rw [← hUV,map_mul,eval_mul] at hz
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
  have h₁' : red U ≠ 0 := by intro he; exact h₁ (by rw [he,eval_zero])
  have h₂' : red V ≠ 0 := by intro he; exact h₂ (by rw [he,eval_zero])
  have hcost := (scaled_degree hU h₁' (even_coeff hu)).1
  have hcost' := (scaled_degree hV h₂' (even_coeff hi)).1
  rw [← hUV,mul_comp] at h
  have he : 0 < evenCount m := by unfold evenCount; omega
  by_cases hx : b=6*u
  · rw [hx] at hU
    exact Or.inl (full_even hu (by omega) hE hU h ha hb h₁)
  have hx' : c=6*i := by omega
  rw [hx'] at hV
  rw [mul_comm] at h
  exact Or.inr (full_even hi (by omega) hE hV h ha hb h₂)

end FibRoot.Triples.Gap
