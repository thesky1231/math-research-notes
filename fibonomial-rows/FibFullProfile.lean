import FibStrongDegree
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Factor profiles in both classes of half-degrees

For 3 ∤ m the extra power of two sharpens the unbalanced profile.
For m=3E both centers have a one-unit deficit. The same factor must
carry the full content at both centers. Consequently the other
factor must contain at least 3 times the two-part of E degrees.
-/

namespace FibRoot.Triples.Gap

open Polynomial

variable {m e r b t u v i j : ℕ} {f g : ℤ[X]}

private lemma profile_from_anchor (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
    (hr : 2^r ∣ evenCount m)
    (hu : red (Phi f) = X^u*(X+1)^v)
    (hi : red (Phi g) = X^i*(X+1)^j)
    (hE : u+i=evenCount m) (hO : v+j=oddCount m)
    (anchor : EvenSide (Phi f) u (evenCount m) r) : Profile m r f g := by
  have h := minority hm h3 hfg hu hi hO anchor
  have hpart : 2^r ∣ u := dvd_trans (dvd_mul_left _ _) anchor.1
  have hint : 2^r ≤ evenCount m-u :=
    Nat.le_of_dvd (by have := anchor.2.1; omega) (Nat.dvd_sub hr hpart)
  have hd := (red_degree_pair hfg).1.symm.trans (root_degree hu)
  have hd' := (red_degree_pair hfg).2.symm.trans (root_degree hi)
  rw [red_phi] at hu hi
  exact ⟨u,v,i,j,hE,hO,hu,hi,hd,hd',anchor.1,by omega,h⟩

theorem strong_profile (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
    (hr : m = 2^r*b) (hb : Odd b) (he : 2^t ∣ evenCount m) :
    (Profile m t f g ∧ 2^(r+1) ∣ f.natDegree) ∨
    (Profile m t g f ∧ 2^(r+1) ∣ g.natDegree) := by
  have h : Phi (Q m) = Phi f * Phi g := by rw [hfg, phi_mul]
  obtain ⟨u,v,i,j,hE,hO,hu,hi⟩ := split_mod_two h
  rcases orient_even hm h he hu hi hE with h₁ | h₂
  · exact Or.inl ⟨profile_from_anchor hm h3 hfg he hu hi hE hO h₁,
      strong_divisibility hm hr hb hfg h₁⟩
  have hgf := hfg.trans (mul_comm _ _)
  exact Or.inr ⟨profile_from_anchor hm h3 hgf he hi hu (by omega) (by omega) h₂,
    strong_divisibility hm hr hb hgf h₂⟩

private lemma degree_when_unshared (h : Profile m t f g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hz : ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0))
    (hd : 2^(r+1) ∣ f.natDegree) : 2^(r+1) ∣ oddCount m - 1 := by
  rw [← ((h.consequences hf hg).2.2 hz).1]
  exact hd

theorem unshared_divisibility (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hr : m=2^r*b) (hb : Odd b)
    (hz : ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) :
    2^(r+1) ∣ oddCount m - 1 := by
  rcases strong_profile hm h3 hfg hr hb (t := 0) (by simp) with ⟨h,hd⟩|⟨h,hd⟩
  · exact degree_when_unshared h hf hg hz hd
  exact degree_when_unshared h hg hf (fun h' => hz h'.symm) hd

/-- When 3 does not divide the half-degree, a factorization without
a shared zero modulo two can occur at even m only when m ≡ 2 mod 12. -/
theorem unshared_even (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) (he : Even m)
    (hz : ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) :
    m % 12 = 2 := by
  obtain ⟨r,b,hb,hr⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  have hd := unshared_divisibility hm h3 hfg hf hg hr hb hz
  unfold oddCount evenCount at hd
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at hb
  rcases r with _ | _ | r
  · norm_num at hr
    omega
  · norm_num at hr hd
    omega
  obtain ⟨a,ha⟩ := hd
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at hr
  rw [pow_succ',pow_succ',pow_succ',mul_assoc,mul_assoc,mul_assoc] at ha
  omega


lemma balanced_odd_model (e : ℕ) (he : 0 < e) :
    ∃ H : ℤ[X], (Phi (Q (3*e))).comp (lin 1 (2^3)) =
      C ((2 : ℤ)^(6*e-1)) * H ∧ (red H).eval 0 ≠ 0 := by
  obtain ⟨A,ha,ha'⟩ := block_one_plus.scale e
  obtain ⟨B,hb,hb'⟩ := block_one_minus.scale e
  rw [show lin (-1) (-4) = -(lin 1 4) by simp [lin,add_comm]] at hb
  have hc : (C ((2 : ℤ)^(3*e)))^2 = 2*C ((2 : ℤ)^(6*e-1)) := by
    rw [← map_pow, ← pow_mul, show 3*e*2 = (6*e-1)+1 by omega, pow_succ', map_mul, map_ofNat]
  let S : ℤ[X] := X+2*X^2
  have hs : (lin 1 (2^3)).comp S = (lin 1 4)^2 := by
    simp only [lin,add_comp,mul_comp,C_comp,X_comp,S]
    norm_num
    ring
  have hh : ((Phi (Q (3*e))).comp (lin 1 (2^3))).comp S =
      C ((2 : ℤ)^(6*e-1)) * (A^2+B^2) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [comp_assoc,hs,norm_products,ha,hb,mul_pow,mul_pow,hc]
    ring
  have hsmod : red S = X := by unfold S; rw [map_add,map_mul,red_two,zero_mul,add_zero,red_X]
  obtain ⟨H,hH,hcomp⟩ := pullback_scaling (by rw [hsmod];simp) hh
  refine ⟨H,hH,?_⟩
  have h := congrArg red hcomp
  rw [red_comp,hsmod,comp_X,map_add,map_pow,map_pow,ha',hb'] at h
  rw [h]
  simp [he.ne']

private lemma orientation_balance (hm : 10 < 3*e) (hfg : Q (3*e)=f*g)
    (he : e = 2^r*b) (hb : Odd b)
    (hu : red (Phi f) = X^u*(X+1)^v) (hi : red (Phi g) = X^i*(X+1)^j)
    (hE : u+i=evenCount (3*e)) (hO : v+j=oddCount (3*e))
    (anchor : EvenSide (Phi f) u (evenCount (3*e)) r) :
    2^(r+1) ∣ f.natDegree ∧ f.natDegree + 3 * 2^r ≤ 3*e := by
  have hM : 3*e = 2^r*(3*b) := by rw [he]; ring
  have ho : Odd (3*b) := Odd.mul (by decide) hb
  have hd := strong_divisibility hm hM ho hfg anchor
  have h₀ : evenCount (3*e) = e := by unfold evenCount; omega
  have h₁ : oddCount (3*e) = 2*e := by unfold oddCount; omega
  have hpos : 0 < e := by omega
  have hsq := odd_index_square hm hfg anchor
  have heven := degree_parity hfg hsq
  have hdegree : u+v=f.natDegree :=
    (root_degree hu).symm.trans (red_degree_pair hfg).1
  have hdiv : 2*2^r ∣ u := anchor.1
  have hvdiv : 2^(r+1) ∣ v := by
    have hf : 2^(r+1) ∣ u := by rwa [pow_succ']
    exact (show f.natDegree-u=v by omega) ▸ Nat.dvd_sub hd hf
  have hve : Even v := by
    obtain ⟨z,hz⟩ := hvdiv
    rw [pow_succ',mul_assoc] at hz
    exact ⟨2^r*z,by omega⟩
  obtain ⟨H,hH,hn⟩ := balanced_odd_model e hpos
  rw [hfg,phi_mul,mul_comp] at hH
  obtain ⟨a,c,U,V,hac,hU,hV,hUV⟩ := split_scaling hH
  rw [← hUV,map_mul,eval_mul] at hn
  obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
  have hnU' : red U ≠ 0 := by intro hz; exact hnU (by rw [hz,eval_zero])
  have hnV' : red V ≠ 0 := by intro hz; exact hnV (by rw [hz,eval_zero])
  have hcost := (scaled_degree hU hnU' (odd_coeff hu (by decide))).1
  have hcost' := (scaled_degree hV hnV' (odd_coeff hi (by decide))).1
  have heval : (Phi f).eval (1^2)=2^a*U.eval 0 := by
    have h := congrArg (Polynomial.eval 0) hU
    simpa [lin] using h
  have odd := parity_test hm hfg hsq (Or.inl rfl) heval (by
    rw [← red_eval,Int.cast_zero]
    exact hnU)
  rw [Nat.even_iff] at hve odd
  have huv : a = 3*v := by omega
  have hw : v < 2*e := by omega
  have hv' : 2^(r+1) ∣ 2*e := by rw [pow_succ',he]; exact ⟨b,by ring⟩
  have hvb := Nat.le_of_dvd (show 0 < 2*e-v by omega) (Nat.dvd_sub hv' hvdiv)
  rw [pow_succ'] at hvb
  have hlt : u < e := by rw [← h₀]; exact anchor.2.1
  have hu' : 2^r ∣ u := dvd_trans (dvd_mul_left _ _) hdiv
  have hediv : 2^r ∣ e := ⟨b,he⟩
  have hub := Nat.le_of_dvd (show 0 < e-u by omega) (Nat.dvd_sub hediv hu')
  exact ⟨hd,by omega⟩

/-- In the balanced case one side of every factorization has degree
a multiple of twice the two-part, and the other has degree at least
three times the two-part. This covers all multiples of three. -/
theorem balanced_degrees (hm : 10 < 3*e) (hfg : Q (3*e) = f*g)
    (he : e = 2^r*b) (hb : Odd b) :
    (2^(r+1) ∣ f.natDegree ∧ f.natDegree + 3 * 2^r ≤ 3*e) ∨
    (2^(r+1) ∣ g.natDegree ∧ g.natDegree + 3 * 2^r ≤ 3*e) := by
  have h : Phi (Q (3*e)) = Phi f * Phi g := by rw [hfg, phi_mul]
  obtain ⟨u,v,i,j,hE,hO,hu,hi⟩ := split_mod_two h
  have hr : 2^r ∣ evenCount (3*e) := ⟨b,by unfold evenCount; omega⟩
  rcases orient_even hm h hr hu hi hE with h₁ | h₂
  · exact Or.inl (orientation_balance hm hfg he hb hu hi hE hO h₁)
  have hgf := hfg.trans (mul_comm _ _)
  exact Or.inr (orientation_balance hm hgf he hb hi hu (by omega) (by omega) h₂)

end FibRoot.Triples.Gap
