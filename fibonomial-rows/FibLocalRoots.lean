import FibFullProfile
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Linear factors of the two local polynomials

For a balanced index m = 3 * 2^r * b with b odd, the first
permitted degree 2^(r+1) requires 3 ∣ b.  The corresponding
factor of Q reduces to a pure power of X.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial

variable {E b r u v i j : ℕ} {f g : ℤ[X]}

lemma symmetric_pair_value (n : ℕ) :
    ∃ R : (ZMod 2)[X], R.comp (X+X^2) = X^n + (1+X)^n ∧
      R.eval 1 = if 3 ∣ n then 0 else 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by rw [pow_zero,pow_zero,CharTwo.add_self_eq_zero,zero_comp], by simp⟩
  | one =>
    refine ⟨1, ?_, by simp⟩
    rw [pow_one,pow_one,one_comp,← add_assoc,add_comm X,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  | more n h₁ h₂ =>
    obtain ⟨u,hu,eu⟩ := h₁
    obtain ⟨v,hv,ev⟩ := h₂
    refine ⟨v+X*u, ?_, ?_⟩
    · rw [add_comp,mul_comp,X_comp,hu,hv]
      have he : (X : (ZMod 2)[X])+(1+X) = 1 := by
        rw [← add_assoc,add_comm X,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      calc
        _ = (X+(1+X)) * (X^(n+1)+(1+X)^(n+1)) - X*(1+X)*(X^n+(1+X)^n) := by
          rw [he,one_mul,CharTwo.sub_eq_add]
          ring
        _ = _ := by ring
    rw [eval_add,eval_mul,eval_X,one_mul,eu,ev]
    split_ifs <;> first | omega | decide

private lemma power_has_root {D U V : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n)
    (hcop : IsCoprime U V) (he : U*V = D^n)
    (hd : U.natDegree = n) :
    ∃ x : ZMod 2, D.eval x = 0 := by
  obtain ⟨L,hL⟩ := exists_associated_pow_of_mul_eq_pow' hcop he
  obtain ⟨w, hw⟩ := hL
  have hnon : L^n ≠ 0 := by
    intro h
    rw [← hw,h,zero_mul,natDegree_zero] at hd
    omega
  have hdeg : L.natDegree = 1 := by
    rw [← hw, natDegree_mul hnon w.ne_zero, natDegree_pow, natDegree_eq_zero_of_isUnit w.isUnit,
      Nat.add_zero] at hd
    exact Nat.eq_of_mul_eq_mul_left hn (hd.trans (Nat.mul_one _).symm)
  obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (p:=L) (by
    rw [degree_eq_natDegree (by intro h; simp [h] at hdeg),hdeg]
    rfl)
  refine ⟨x,eq_zero_of_pow_eq_zero (n:=n) ?_⟩
  change L.eval x = 0 at hx
  rw [← eval_pow,← he,← hw,eval_mul,eval_mul,eval_pow,hx,zero_pow hn.ne',zero_mul,zero_mul]

private lemma local_root {U V A B z : ℤ[X]} {D : (ZMod 2)[X]}
    (hz : (red z).natDegree ≠ 0)
    (hh : U.comp z * V.comp z = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E)
    (hE : 0 < E) (hr : E = 2^r*b)
    (hD : D.comp (red z) = X^b+(1+X)^b)
    (hd : (red U).natDegree = 2 * 2^r) :
    ∃ x : ZMod 2, D.eval x = 0 := by
  have hc : IsCoprime (red A) (red B) := by
    rw [ha,hb]
    have hlin : IsCoprime (X : (ZMod 2)[X]) (1+X) := ⟨-1,1,by ring⟩
    exact hlin.pow_left.pow_right
  have hn : red A + red B ≠ 0 := by
    intro h
    rw [ha,hb] at h
    have hh := congrArg (Polynomial.eval 0) h
    simp [hE.ne'] at hh
  have hcop := mod_four_coprime hh hc hn
  rw [red_comp,red_comp] at hcop
  have hp : red U * red V = D^(2*2^r) := by
    apply comp_injective hz
    rw [mul_comp,← red_comp,← red_comp,← map_mul,hh,map_add,map_pow,map_pow,ha,hb,← CharTwo.add_sq,
      pow_comp,hD,hr,mul_comm (2^r) b,pow_mul X b (2^r),pow_mul (1+X : (ZMod 2)[X]) b (2^r),
      ← frobenius_sum,← pow_mul,mul_comm (2^r) 2]
  exact power_has_root (by positivity) (coprime_before_comp hz hcop) hp hd



private lemma first_atom_requires_root {H z A B : ℤ[X]} {D : (ZMod 2)[X]}
    {a : ℤ} {d : ℕ}
    (hm : 10 < 3*E) (hfg : Q (3*E) = f*g) (hr : E=2^r*b)
    (hsq : (((Phi f).eval 1 : ℤ) : ZMod 5)^2=1)
    (ha' : a=16 ∨ a=1) (hd : 0<d)
    (h₁ : (red ((Phi f).comp (C a + X))).coeff (2*2^r) ≠ 0)
    (h₂ : (red ((Phi g).comp (C a + X))).coeff i ≠ 0)
    (he : d*(2*2^r)+d*i = 6*E)
    (hH : (Phi (Q (3*E))).comp (lin a (2^d)) = C ((2 : ℤ)^(6*E-1)) * H)
    (hz : (red z).natDegree ≠ 0)
    (hh : H.comp z = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E)
    (hD : D.comp (red z) = X^b+(1+X)^b)
    (hn : (red H).eval 0 ≠ 0) :
    ∃ x : ZMod 2, D.eval x = 0 := by
  rw [hfg,phi_mul,mul_comp] at hH
  obtain ⟨k,l,U,V,hkl,hU,hV,hUV⟩ := split_scaling hH
  rw [← hUV,map_mul,eval_mul] at hn
  obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
  have hnU' : red U ≠ 0 := by intro h; exact hnU (by rw [h,eval_zero])
  have hnV' : red V ≠ 0 := by intro h; exact hnV (by rw [h,eval_zero])
  obtain ⟨hle,hle',hge⟩ := scaled_degree hU hnU' h₁
  have hle2 := (scaled_degree hV hnV' h₂).1
  have hev : (Phi f).eval a = 2^k * U.eval 0 := by
    simpa [lin] using congrArg (Polynomial.eval 0) hU
  have hodd : ((U.eval 0 : ℤ) : ZMod 2) ≠ 0 := by
    rw [← red_eval,Int.cast_zero]
    exact hnU
  have hk : Even k := by
    rcases ha' with rfl | rfl
    · have hv : (Phi f).eval ((-4)^2) = 2^k * U.eval 0 := by
        rwa [show (-4 : ℤ)^2 = 16 by decide]
      have h5 := strip_residue hm hfg (Or.inr (Or.inl rfl)) hv hodd
      rw [equal_mod_five (Phi f) (show ((1 : ℤ) : ZMod 5) = ((16 : ℤ) : ZMod 5) by decide),
        hev,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_pow,h5,mul_one,
        ← pow_mul,mul_comm k 2,pow_mul] at hsq
      rcases Nat.even_or_odd k with he' | ho
      · exact he'
      rw [show (2 : ZMod 5)^2 = -1 by decide,ho.neg_one_pow] at hsq
      exact (by decide : (-1 : ZMod 5) ≠ 1) hsq |>.elim
    exact parity_test hm hfg hsq (Or.inl rfl) (by simpa using hev) hodd
  have heven : Even (d * (2 * 2^r)) := by
    exact (even_two.mul_right _).mul_left _
  rw [Nat.even_iff] at hk heven
  have hke : k = d * (2*2^r) := by omega
  rw [hke] at hle'
  have Hdeg := le_antisymm (Nat.le_of_mul_le_mul_left hle' hd) (hge hke)
  rw [← hUV,mul_comp] at hh
  exact local_root hz hh ha hb (by omega) hr hD Hdeg

private lemma both_odd_products (E : ℕ) (he : 0 < E) :
    ∃ H A B : ℤ[X], (Phi (Q (3*E))).comp (lin 1 (2^3)) =
      C ((2 : ℤ)^(6*E-1)) * H ∧ H.comp (X+2*X^2)=A^2+B^2 ∧
      red A=X^E ∧ red B=(1+X)^E ∧ (red H).eval 0 ≠ 0 := by
  obtain ⟨A,ha,ha'⟩ := block_one_plus.scale E
  obtain ⟨B,hb,hb'⟩ := block_one_minus.scale E
  rw [show lin (-1) (-4) = -(lin 1 4) by simp [lin,add_comm]] at hb
  have hc : (C ((2 : ℤ)^(3*E)))^2 = 2*C ((2 : ℤ)^(6*E-1)) := by
    rw [← map_pow, ← pow_mul, show 3*E*2 = (6*E-1)+1 by omega, pow_succ', map_mul, map_ofNat]
  let S : ℤ[X] := X+2*X^2
  have hs : (lin 1 (2^3)).comp S = (lin 1 4)^2 := by
    simp only [lin,add_comp,mul_comp,C_comp,X_comp,S]
    norm_num
    ring
  have hh : ((Phi (Q (3*E))).comp (lin 1 (2^3))).comp S =
      C ((2 : ℤ)^(6*E-1)) * (A^2+B^2) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [comp_assoc,hs,norm_products,ha,hb,mul_pow,mul_pow,hc]
    ring
  have hsmod : red S = X := by unfold S; rw [map_add,map_mul,red_two,zero_mul,add_zero,red_X]
  obtain ⟨H,hH,hcomp⟩ := pullback_scaling (by rw [hsmod];simp) hh
  refine ⟨H,B,A,hH,hcomp.trans (add_comm _ _),hb',ha',?_⟩
  have h := congrArg red hcomp
  rw [red_comp,hsmod,comp_X,map_add,map_pow,map_pow,ha',hb'] at h
  rw [h]
  simp [he.ne']



private lemma degree_total (hfg : Q (3*E) = f*g) :
    f.natDegree + g.natDegree = 3*E := by
  have hn : f*g ≠ 0 := hfg ▸ (Q_monic (3*E)).1.ne_zero
  rw [← natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),← hfg]
  exact (Q_monic (3*E)).2

/-- A factor of Q with the first permitted degree comes from the
even local class only and forces one more factor of three in the index. -/
theorem balanced_first_requires_nine (hm : 10 < 3*E) (hfg : Q (3*E) = f*g)
    (hr : E = 2^r*b) (hb : Odd b)
    (hf : f.natDegree = 2*2^r) :
    3 ∣ b ∧ red f = X^(2*2^r) := by
  have h : Phi (Q (3*E)) = Phi f * Phi g := by rw [hfg,phi_mul]
  obtain ⟨u,v,i,j,hE,hO,hu,hi⟩ := split_mod_two h
  have hE' : evenCount (3*E) = E := by unfold evenCount; omega
  have hO' : oddCount (3*E) = 2*E := by unfold oddCount; omega
  have he : 2^r ∣ evenCount (3*E) := ⟨b,hE'.trans hr⟩
  have hanchor : EvenSide (Phi f) u (evenCount (3*E)) r := by
    refine (orient_even hm h he hu hi hE).resolve_right ?_
    intro h'
    have hM : 3*E = 2^r*(3*b) := by rw [hr];ring
    have hg := strong_divisibility hm hM (Odd.mul (by decide : Odd 3) hb)
      (hfg.trans (mul_comm _ _)) h'
    have hsum : 2^(r+1) ∣ 3*E := by
      rw [← degree_total hfg]
      exact dvd_add (by rw [hf,pow_succ']) hg
    rw [pow_succ,hM] at hsum
    have hd := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos r) hsum
    exact (Nat.not_even_iff_odd.mpr (Odd.mul (by decide : Odd 3) hb)) (even_iff_two_dvd.mpr hd)
  have hsq := odd_index_square hm hfg hanchor
  have hdegree : u+v=2*2^r :=
    (root_degree hu).symm.trans ((red_degree_pair hfg).1.trans hf)
  have hp : 0 < b := by obtain ⟨k,hk⟩ := hb;omega
  by_cases hzero : u=0
  · have hv : v=2*2^r := by omega
    obtain ⟨H,A,B,hH,hh,ha,hb',hn⟩ := both_odd_products E (by omega)
    have hz : red (X+2*X^2) = X := by
      rw [map_add,map_mul,red_two,zero_mul,add_zero,red_X]
    obtain ⟨x,hx⟩ := first_atom_requires_root (D:=X^b+(1+X)^b) hm hfg hr hsq
      (Or.inr rfl) (by decide)
      (by rw [← hv];exact odd_coeff hu (by decide)) (odd_coeff hi (by decide))
      (by omega) hH (by rw [hz];simp) hh ha hb' (by rw [hz,comp_X]) hn
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl|rfl
    · simp [hp.ne'] at hx
    simp [CharTwo.add_self_eq_zero,hp.ne'] at hx
  have huv : 2*2^r ≤ u := Nat.le_of_dvd (by omega) hanchor.1
  have hu' : u=2*2^r := by omega
  refine ⟨?_,?_⟩
  · obtain ⟨H,A,B,hH,hh,ha,hb'⟩ := even_model _ hm
    rw [hE'] at hH ha hb'
    obtain ⟨D,hD,heval⟩ := symmetric_pair_value b
    have hn := even_nonzero (by omega : 0<E) hh ha hb'
    obtain ⟨x,hx⟩ := first_atom_requires_root (D:=D) hm hfg hr hsq
      (Or.inl rfl) (by decide)
      (by rw [← hu'];exact even_coeff hu) (even_coeff hi)
      (by omega) hH (by rw [map_add,map_pow,red_X];exact S_degree) hh ha hb'
      (by rw [map_add,map_pow,red_X];exact hD) hn
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl|rfl
    · have hh' := congrArg (Polynomial.eval 0) hD
      simp [hx,hp.ne'] at hh'
    rw [heval] at hx
    exact of_not_not fun h => by simp [h] at hx
  rw [red_phi,hu',show v=0 by omega,pow_zero,mul_one] at hu
  exact hu

/-- In the balanced case no nonconstant factor has degree below
twice the two-part, or equal to it when three divides m exactly once. -/
theorem balanced_minimum (hm : 10 < 3*E) (hfg : Q (3*E) = f*g)
    (hr : E = 2^r*b) (hb : Odd b) (hf : 0 < f.natDegree) :
    2*2^r ≤ f.natDegree ∧ (¬3 ∣ b → 3*2^r ≤ f.natDegree) := by
  have htot := degree_total hfg
  have hp := Nat.two_pow_pos r
  rcases balanced_degrees hm hfg hr hb with ⟨hdiv,_⟩ | ⟨_,hsize⟩
  · rw [pow_succ'] at hdiv
    refine ⟨Nat.le_of_dvd hf hdiv,?_⟩
    intro h3
    have hne : f.natDegree ≠ 2*2^r := fun he =>
      h3 (balanced_first_requires_nine hm hfg hr hb he).1
    have hsmall := Nat.le_of_dvd hf hdiv
    have hmore := Nat.le_of_dvd (show 0 < f.natDegree-2*2^r by omega)
      (Nat.dvd_sub hdiv (dvd_refl _))
    omega
  omega


end FibRoot.Triples.Gap
