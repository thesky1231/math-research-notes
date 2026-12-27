import FibPrimeDegree
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Binary divisor degrees in the normalized even model

Over the two-element field put D_b(Y+Y²)=Y^b+(1+Y)^b.
The normalized even factor selects an actual divisor of D_b.
The corresponding geometric sum bounds the degree using orders of two.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

private lemma ratio_order {K : Type} [Field K] {m : ℕ}
    (hpos : 0 < m) (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
    (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) :
    orderOf (x/y) ∣ m ∧ orderOf (x/y) ≠ 1 ∧ x/y ≠ 0 := by
  have h := geom_sum₂_mul x y m
  rw [hg,zero_mul] at h
  have he := sub_eq_zero.mp h.symm
  have hy : y ≠ 0 := by
    intro hzero
    rw [hzero,zero_pow hpos.ne'] at he
    exact hxy ⟨eq_zero_of_pow_eq_zero he,hzero⟩
  have hpow : (x/y)^m = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hy)]
  have hne : x/y ≠ 1 := by
    intro hh
    have hx := (div_eq_one_iff_eq hy).mp hh
    rw [hx, geom_sum₂_self] at hg
    exact mul_ne_zero hm (pow_ne_zero _ hy) hg
  refine ⟨orderOf_dvd_of_pow_eq_one hpow,?_,?_⟩
  · intro h1
    have hv := pow_orderOf_eq_one (x/y)
    rw [h1,pow_one] at hv
    exact hne hv
  intro hz
  rw [hz, zero_pow hpos.ne'] at hpow
  exact zero_ne_one hpow

private lemma order_dvd {K : Type} [Field K] [Fintype K] {m d q t : ℕ}
    (hq : 0 < q) (hpos : 0 < m)
    (ht : ∀ p : ℕ, p.Prime → p ∣ m → t ∣ orderOf (q : ZMod p))
    (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
    (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) (hcard : Fintype.card K=q^d) :
    t ∣ d := by
  obtain ⟨ho,h1,hn⟩ := ratio_order hpos hm x y hxy hg
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
  apply dvd_trans (ht p hp (dvd_trans hpd ho))
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one (x/y) hn)
  rw [hcard] at hd
  have hmod : 1 ≡ q^d [MOD p] := (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ q^d)).mpr (dvd_trans hpd hd)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  apply orderOf_dvd_of_pow_eq_one
  simpa using hcast

private lemma irr_order {m q t : ℕ} [Fact q.Prime] (hpos : 0 < m) (hm : (m : ZMod q) ≠ 0)
    (ht : ∀ p : ℕ, p.Prime → p ∣ m → t ∣ orderOf (q : ZMod p))
    {F A B : (ZMod q)[X]} (hf : Irreducible F) (hc : IsCoprime A B)
    (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
    t ∣ F.natDegree := by
  let : Fact (Irreducible F) := ⟨hf⟩
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let : Fintype (AdjoinRoot F) := Module.fintypeOfFintype pb.basis
  let f := AdjoinRoot.mk F
  have hcard : Fintype.card (AdjoinRoot F) = q^F.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), pb.finrank]
    simp [pb,AdjoinRoot.powerBasis_dim]
  have hm' : (m : AdjoinRoot F) ≠ 0 := by
    have h := (AdjoinRoot.of F).injective.ne hm
    simpa using h
  have hxy : ¬ (f A=0 ∧ f B=0) := by
    rintro ⟨ha,hb⟩
    have h := hc.map f
    rw [ha,hb] at h
    exact not_isCoprime_zero_zero h
  have he : f (∑ i ∈ range m, A^i*B^(m-1-i)) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
  simp only [map_sum,map_mul,map_pow] at he
  exact order_dvd (Fact.out : q.Prime).pos hpos ht hm' (f A) (f B) hxy he hcard

theorem geometric_order {m q t : ℕ} [Fact q.Prime] (hpos : 0 < m) (hm : (m : ZMod q) ≠ 0)
    (ht : ∀ p : ℕ, p.Prime → p ∣ m → t ∣ orderOf (q : ZMod p))
    {F A B : (ZMod q)[X]} (hc : IsCoprime A B)
    (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
    t ∣ F.natDegree := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => rw [natDegree_zero]; exact dvd_zero _
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu]; exact dvd_zero _
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha]
    exact dvd_add (irr_order hpos hm ht hi hc (dvd_trans (dvd_mul_right _ _) hd))
      (ih (dvd_trans (dvd_mul_left _ _) hd))

/-- A common divisor of the orders of two at primes dividing b
divides the degree of every divisor of the binary radical. -/
lemma binary_order {b : ℕ} (hb : Odd b) {F : (ZMod 2)[X]} (h : F ∣ X^b+(1+X)^b)
    (t : ℕ) (ht : ∀ p : ℕ, p.Prime → p ∣ b → t ∣ orderOf (2 : ZMod p)) :
    t ∣ F.natDegree := by
  have hp : 0 < b := by obtain ⟨i,hi⟩ := hb; omega
  have hbo : (b : ZMod 2) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr hd)
  have hc : IsCoprime (X : (ZMod 2)[X]) (1+X) := ⟨-1,1,by ring⟩
  apply geometric_order (t:=t) hp hbo (fun p hq hd => by simpa using ht p hq hd) hc
  have he := geom_sum₂_mul (X : (ZMod 2)[X]) (1+X) b
  rw [show (X : (ZMod 2)[X])-(1+X)=1 by
      rw [CharTwo.sub_eq_add,← add_assoc,add_comm X,add_assoc,CharTwo.add_self_eq_zero,add_zero],
    mul_one,CharTwo.sub_eq_add] at he
  rw [he]
  exact h

lemma normalized_binary_order {b k : ℕ} (hb : Odd b)
    (h : ∃ D U : (ZMod 2)[X], D.comp (X+X^2)=X^b+(1+X)^b ∧ U ∣ D ∧ U.natDegree=k)
    (t : ℕ) (ht : ∀ p : ℕ, p.Prime → p ∣ b → t ∣ orderOf (2 : ZMod p)) :
    t ∣ 2*k := by
  obtain ⟨D,U,hD,⟨V,hV⟩,hU⟩ := h
  have hdiv : U.comp (X+X^2) ∣ X^b+(1+X)^b := by
    rw [← hD,hV,mul_comp]
    exact dvd_mul_right _ _
  have hd : (X+X^2 : (ZMod 2)[X]).natDegree=2 := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]
    simp
  have he := binary_order hb hdiv t ht
  rwa [natDegree_comp,hU,hd,mul_comm] at he


private lemma local_factor {E r b : ℕ} {U V A B z : ℤ[X]} {D : (ZMod 2)[X]}
    (hz : (red z).natDegree ≠ 0)
    (hh : U.comp z * V.comp z = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E)
    (hE : 0 < E) (hr : E = 2^r*b)
    (hD : D.comp (red z) = X^b+(1+X)^b)
    (hnU : red U ≠ 0) :
    ∃ L : (ZMod 2)[X], L ∣ D ∧ (red U).natDegree=2*2^r*L.natDegree := by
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

  obtain ⟨L,⟨w,hw⟩⟩ := exists_associated_pow_of_mul_eq_pow' (coprime_before_comp hz hcop) hp
  have hnon : L^(2*2^r) ≠ 0 := by intro h; rw [← hw,h,zero_mul] at hnU; contradiction
  refine ⟨L,?_,?_⟩
  · apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by positivity : (2:ℕ)*2^r ≠ 0)).mp
    rw [← hp,← hw]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [← hw,natDegree_mul hnon w.ne_zero,natDegree_pow,natDegree_eq_zero_of_isUnit w.isUnit,
    Nat.add_zero]


variable {m r b u v i j k : ℕ} {f g : ℤ[X]}

/-- On the side with even normalized multiplicity the quotient k
is the degree of an actual divisor of D_b. -/
theorem profile_divisor (hm : 10 < m) (hr : evenCount m=2^r*b) (hb : Odd b)
    (hfg : Q m=f*g) (hu : red f=X^u*(X+1)^v) (hi : red g=X^i*(X+1)^j)
    (he : u+i=evenCount m) (hk : u=2*2^r*k) :
    ∃ D U : (ZMod 2)[X], D.comp (X+X^2)=X^b+(1+X)^b ∧ U ∣ D ∧ U.natDegree=k := by
  rw [← red_phi] at hu hi
  obtain ⟨H,A,B,hH,hh,ha,hb'⟩ := even_model m hm
  rw [hfg,phi_mul,mul_comp] at hH
  obtain ⟨a,c,U,V,hac,hU,hV,hUV⟩ := split_scaling hH
  have hp : 0 < evenCount m := by unfold evenCount;omega
  have hn := even_nonzero hp hh ha hb'
  rw [← hUV,map_mul,eval_mul] at hn
  obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
  have hnU' : red U ≠ 0 := by intro h; exact hnU (by rw [h,eval_zero])
  have hnV' : red V ≠ 0 := by intro h; exact hnV (by rw [h,eval_zero])
  obtain ⟨h₁,h₂,h₃⟩ := scaled_degree hU hnU' (even_coeff hu)
  obtain ⟨h₄,h₅,h₆⟩ := scaled_degree hV hnV' (even_coeff hi)
  rw [← hUV,mul_comp] at hh
  have hfull : a=6*u := by
    by_contra h
    have hi' : c=6*i := by omega
    have hv := h₆ hi'
    have hdim : (red V).natDegree=i := by omega
    have hdiv := normalized_degree_dvd ((mul_comm _ _).trans hh) ha hb' hp
      (show 2^r ∣ evenCount m from ⟨b,hr⟩)
    rw [hdim] at hdiv
    have he' : 2*2^r ∣ 2^r*b := by
      rw [← hr,← he]
      exact dvd_add (show 2*2^r ∣ u from ⟨k,hk⟩) hdiv
    rw [mul_comm 2 (2^r)] at he'
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos r) he'
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr h2)
  have hdim : (red U).natDegree=u := by have := h₃ hfull; omega
  obtain ⟨D,hD⟩ := symmetric_pair b
  obtain ⟨L,hL,hk'⟩ := local_factor (D:=D)
    (by rw [map_add,map_pow,red_X];exact S_degree) hh ha hb' hp hr
    (by rw [map_add,map_pow,red_X];exact hD) hnU'
  exact ⟨D,L,hD,hL,Nat.eq_of_mul_eq_mul_left (by positivity) (hk'.symm.trans (hdim.trans hk))⟩

/-- The possible degrees of one oriented non-unit factor. -/
lemma binary_degree_options (hm : 10 < m) (hp : m.Prime) (hr : evenCount m=2^r*b) (hb : Odd b)
    (hn : ¬ Irreducible (Q m)) :
    ∃ d k v : ℕ, 0 < d ∧ 2*k < b ∧
      (v=0 ∨ v=oddCount m-1) ∧ d=2*2^r*k+v ∧
      (∀ h : ℕ, (∀ p : ℕ, p.Prime → p ∣ b → h ∣ orderOf (2 : ZMod p)) → h ∣ 2*k) ∧
      (∃ j : ℕ, j ≤ 1 ∧ j ≤ d ∧ orderOf (5 : ZMod m) ∣ d-j) := by
  have h3 : ¬ 3 ∣ m := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h'|h' <;> omega
  have hnunit : ¬ IsUnit (Q m) :=
    not_isUnit_of_natDegree_pos _ (by rw [(Q_monic _).2]; omega)
  have hmul : ¬ ∀ f g, Q m = f*g → IsUnit f ∨ IsUnit g := fun h => hn ⟨hnunit,h⟩
  push Not at hmul
  obtain ⟨f,g,hfg,hf,hg⟩ := hmul
  have hgf := hfg.trans (mul_comm _ _)
  obtain ⟨F,G,hFG,hF,hprof⟩ : ∃ F G : ℤ[X], Q m = F*G ∧ ¬IsUnit F ∧ Profile m r F G := by
    rcases oriented_profile hm h3 hfg (show 2^r ∣ evenCount m from ⟨b,hr⟩) with h | h
    · exact ⟨f,g,hfg,hf,h⟩
    exact ⟨g,f,hgf,hg,h⟩
  obtain ⟨u,v,i,j,he,_,hu,hi,hD,_,⟨k,hk⟩,hbound,_,hv⟩ := hprof
  have hd := degree_at_least_two (by omega) hFG hF
  have hkb : 2*k+1 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [← hr,show 2^r*(2*k+1)=u+2^r by rw [hk]; ring]
    exact hbound
  have hdiv := profile_divisor hm hr hb hFG hu hi he hk
  refine ⟨F.natDegree,k,v,by omega,by omega,hv,by omega,
    normalized_binary_order hb hdiv,?_⟩
  rcases degree_restriction hm hp hFG with h | h
  · exact ⟨0,by decide,Nat.zero_le _,by simpa using h⟩
  exact ⟨1,le_rfl,by omega,h⟩


end FibRoot.Triples.Gap
