import FibOddModel

/-!
# No middle-degree splitting away from multiples of three

We prove the factor-degree gap and the forced degree pair in the
absence of a shared zero modulo two. Both conclusions concern the
integral Dickson lift for the positive Fibonomial row.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

private lemma constant_zero {A B : ℤ[X]} {r : ℕ}
    (he : red A * red B = X^r) (ha : 0 < (red A).natDegree) :
    (2 : ℤ) ∣ A.eval 0 := by
  have h : red A * red B = X^r * 1 := by rw [he,mul_one]
  obtain ⟨i,j,U,V,_,hi,_,huv⟩ := divide_prime_power prime_X h
  have hp : 0 < i := by
    by_contra! hn
    rw [show i=0 by omega,pow_zero,one_mul] at hi
    have hunit : IsUnit U := isUnit_iff_dvd_one.mpr ⟨V,huv.symm⟩
    rw [hi,natDegree_eq_zero_of_isUnit hunit] at ha
    omega
  have hcast : ((A.eval 0 : ℤ) : ZMod 2) = 0 := by
    rw [← red_eval,Int.cast_zero,hi,eval_mul,eval_pow,eval_X,zero_pow hp.ne',zero_mul]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast

private lemma remaining_valuation {A B : ℤ[X]} {r : ℕ} {z : ℤ}
    (h : red A * red B = X^r) (ha : 0 < (red A).natDegree)
    (hb : 0 < (red B).natDegree) (he : A.eval 0 * B.eval 0 = 4*z)
    (hz : (z : ZMod 2) ≠ 0) :
    ∃ u : ℤ, A.eval 0=2*u ∧ (u : ZMod 2) ≠ 0 := by
  obtain ⟨u,hu⟩ := constant_zero h ha
  obtain ⟨v,hv⟩ := constant_zero ((mul_comm _ _).trans h) hb
  refine ⟨u,hu,?_⟩
  have hh : z=u*v := by rw [hu,hv] at he; linarith
  rw [hh, Int.cast_mul] at hz
  exact left_ne_zero_of_mul hz

variable {m r u v i j : ℕ} {f g : ℤ[X]}

theorem minority (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
    (hu : red (Phi f) = X^u*(X+1)^v)
    (hi : red (Phi g) = X^i*(X+1)^j)
    (hO : v+j=oddCount m)
    (anchor : EvenSide (Phi f) u (evenCount m) r) :
    Even f.natDegree ∧ (v=0 ∨ v=oddCount m-1) := by
  have hsq := odd_index_square hm hfg anchor
  have heven := degree_parity hfg hsq
  refine ⟨heven,?_⟩
  have hdegree : u+v=f.natDegree :=
    (root_degree hu).symm.trans (red_degree_pair hfg).1
  have hve : Even v := by
    obtain ⟨k,hk⟩ := anchor.1
    rw [mul_assoc] at hk
    obtain ⟨l,hl⟩ := heven
    rw [Nat.even_iff]
    omega
  obtain ⟨k,t,J,ht,hk,hJ,hred,z,hz,hz'⟩ := odd_model hm h3
  rw [hfg,phi_mul,mul_comp] at hJ
  obtain ⟨a,b,U,V,hab,hU,hV,hUV⟩ := split_scaling hJ
  have hmul : red U * red V = X^(2*k) := by rw [← map_mul,hUV,hred]
  have hn : red U * red V ≠ 0 := by rw [hmul]; exact pow_ne_zero _ X_ne_zero
  obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
  have hsum := natDegree_mul hnU hnV
  rw [hmul,natDegree_X_pow] at hsum
  have ht2 : ((t^2 : ℤ) : ZMod 2) = 1 := by rcases ht with rfl | rfl <;> decide
  obtain ⟨h₁,h₂,_⟩ := scaled_degree hU hnU (odd_coeff hu ht2)
  obtain ⟨h₃,h₄,_⟩ := scaled_degree hV hnV (odd_coeff hi ht2)
  have ha : a=3*v ∨ a+2=3*v := by omega
  have hdim : (red U).natDegree=v ∨ (red U).natDegree+1=v := by omega
  by_cases emptyU : (red U).natDegree=0
  · rw [Nat.even_iff] at hve
    omega
  by_cases emptyV : (red V).natDegree=0
  · rw [Nat.even_iff] at hve
    omega
  have val : U.eval 0 * V.eval 0=4*z := by rw [← eval_mul,hUV,hz]
  obtain ⟨x,hx,hodd⟩ := remaining_valuation hmul (by omega) (by omega) val hz'
  have hv : (Phi f).eval (t^2)=2^(a+1)*x := by
    have eq := congrArg (Polynomial.eval 0) hU
    rw [eval_comp,eval_mul,eval_C,hx] at eq
    rw [show (lin (t^2) (2^3)).eval 0 = t^2 by simp [lin]] at eq
    rw [eq,pow_succ,mul_assoc]
  have hb := parity_test hm hfg hsq ht hv hodd
  rw [Nat.even_iff] at hve hb
  omega


/-- A factor on the side carrying the full even-center content.
The exponent r can be any nonnegative integer with 2^r dividing E. -/
def Profile (m r : ℕ) (f g : ℤ[X]) : Prop :=
  ∃ u v i j : ℕ, u+i=evenCount m ∧ v+j=oddCount m ∧
    red f = X^u*(X+1)^v ∧ red g = X^i*(X+1)^j ∧
    f.natDegree=u+v ∧ g.natDegree=i+j ∧
    2*2^r ∣ u ∧ u+2^r ≤ evenCount m ∧ Even f.natDegree ∧ (v=0 ∨ v=oddCount m-1)

private lemma profile_one (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m = f*g)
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

theorem oriented_profile (hm : 10 < m) (h3 : ¬3 ∣ m)
    (hfg : Q m = f*g) (hr : 2^r ∣ evenCount m) :
    Profile m r f g ∨ Profile m r g f := by
  have h : Phi (Q m) = Phi f * Phi g := by rw [hfg, phi_mul]
  obtain ⟨u,v,i,j,he,ho,hu,hi⟩ := split_mod_two h
  rcases orient_even hm h hr hu hi he with hf | hg
  · exact Or.inl (profile_one hm h3 hfg hr hu hi he ho hf)
  exact Or.inr (profile_one hm h3 (hfg.trans (mul_comm _ _)) hr hi hu
    (by omega) (by omega) hg)

private lemma zero_test {k l : ℕ} (hf : red f = X^k*(X+1)^l) :
    f.eval 0 % 2 = 0 ↔ 0 < k := by
  have h : ((f.eval 0 : ℤ) : ZMod 2) = 0 ↔ f.eval 0 % 2 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat] using
      (Int.dvd_iff_emod_eq_zero : (2:ℤ) ∣ f.eval 0 ↔ f.eval 0 % 2 = 0)
  rw [← h, ← red_eval, hf, Int.cast_zero]
  cases k <;> simp

theorem Profile.consequences (h : Profile m r f g) (hf : 2 ≤ f.natDegree)
    (hg : 2 ≤ g.natDegree) :
    min f.natDegree g.natDegree ≤ evenCount m + 1 ∧
    ((f.eval 0 % 2=0 ∧ g.eval 0 % 2=0) →
      min f.natDegree g.natDegree ≤ evenCount m - 2^r) ∧
    (¬(f.eval 0 % 2=0 ∧ g.eval 0 % 2=0) →
      f.natDegree=oddCount m-1 ∧ g.natDegree=evenCount m+1) := by
  obtain ⟨u,v,i,j,hE,hO,hu,hi,hd,hd',hdu,hbound,_,hv⟩ := h
  have he := Nat.two_pow_pos r
  rw [zero_test hu, zero_test hi]
  by_cases hpos : 0 < u
  · have := Nat.le_of_dvd hpos hdu
    omega
  omega

/-- Main gap theorem, independent of auxiliary choices. -/
theorem degree_gap (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m=f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
    min f.natDegree g.natDegree ≤ evenCount m + 1 := by
  rcases oriented_profile hm h3 hfg (r := 0) (by simp) with h | h
  · exact (h.consequences hf hg).1
  rw [min_comm]
  exact (h.consequences hg hf).1

/-- A shared root at zero gives the sharper bound E - 2^r. -/
theorem shared_gap (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m=f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hr : 2^r ∣ evenCount m) (hz : f.eval 0 % 2=0 ∧ g.eval 0 % 2=0) :
    min f.natDegree g.natDegree ≤ evenCount m - 2^r := by
  rcases oriented_profile hm h3 hfg hr with h | h
  · exact (h.consequences hf hg).2.1 hz
  rw [min_comm]
  exact (h.consequences hg hf).2.1 hz.symm

/-- Without a shared root at zero the two degrees are forced. -/
theorem forced_pair (hm : 10 < m) (h3 : ¬3 ∣ m) (hfg : Q m=f*g)
    (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hz : ¬(f.eval 0 % 2=0 ∧ g.eval 0 % 2=0)) :
    (f.natDegree=oddCount m-1 ∧ g.natDegree=evenCount m+1) ∨
    (g.natDegree=oddCount m-1 ∧ f.natDegree=evenCount m+1) := by
  rcases oriented_profile hm h3 hfg (r := 0) (by simp) with h | h
  · exact Or.inl ((h.consequences hf hg).2.2 hz)
  exact Or.inr ((h.consequences hg hf).2.2 (fun h' => hz h'.symm))

end FibRoot.Triples.Gap
