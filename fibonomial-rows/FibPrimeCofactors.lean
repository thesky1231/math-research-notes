import FibPrimeDegree

/-!
# A prime-divisor test for composite half-degrees

In the five-element projection, if m = a p, at most a degrees
escape the order restriction attached to the prime p. We combine
this with the two-adic profile of the oriented factor.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

local instance cofactor_five : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {m p a b r c k t j d : ℕ} {f g : ℤ[X]}

private lemma scalar_root (m : ℕ) (hp : p.Prime) (hp' : 10 < p) :
    ∃ x : ZMod 5, x ≠ 0 ∧ x^p=3*(-1)^m := by
  let z := (3 : ZMod 5)*(-1)^m
  have hz : z ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have h4 : z^4=1 := by
    unfold z
    rw [mul_pow,← pow_mul,mul_comm m,pow_mul,show (-1:ZMod 5)^4=1 by decide,one_pow,mul_one]
    decide
  have h : z^p=z^(p%4) := by
    conv_lhs => rw [← Nat.mod_add_div p 4]
    rw [pow_add,pow_mul,h4,one_pow,mul_one]
  have ho := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho
  rcases (show p%4=1 ∨ p%4=3 from by omega) with h'|h'
  · exact ⟨z,hz,by rw [h,h',pow_one]⟩
  refine ⟨z^3,pow_ne_zero _ hz,?_⟩
  rw [← pow_mul,mul_comm 3 p,pow_mul,h,h',← pow_mul,
    show (3:ℕ)*3=4*2+1 by decide,pow_add,pow_mul,h4,one_pow,one_mul,pow_one]

/-- The degree of every integral factor lies in one of the first
a+1 residue classes modulo the order of five at p. This applies even
if a contains p or if m is divisible by five. -/
theorem cofactor_degree (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a)
    (hm : m=a*p) (hfg : Q m=f*g) :
    ∃ j : ℕ, j ≤ a ∧ j ≤ f.natDegree ∧ orderOf (5 : ZMod p) ∣ f.natDegree-j := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz,he⟩ := scalar_root m hp hp'
  let U := (X-C 2 : (ZMod 5)[X])^a
  let V := C z * (X-C (-2) : (ZMod 5)[X])^a
  have hc : IsCoprime U V := by
    unfold U V
    rw [isCoprime_mul_unit_left_right (hz.isUnit.map C)]
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (by exact (by decide : (2 : ZMod 5)-(-2) ≠ 0).isUnit)).pow
  have hne : U-V ≠ 0 := by
    intro h
    have hx := congrArg (Polynomial.eval (-2)) (sub_eq_zero.mp h)
    simp [U,V,ha.ne',show (-2 : ZMod 5)-2=1 by decide] at hx
  have hdeg : (U-V).natDegree ≤ a := by
    apply le_trans (natDegree_sub_le _ _)
    unfold U V
    apply max_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  have hsub : red5 f ∣ U^p-V^p := by
    unfold U V
    rw [mul_pow,← map_pow,he,← pow_mul,← pow_mul,← hm]
    apply dvd_trans _ (shape_five m)
    rw [hfg,map_mul]
    exact dvd_mul_right _ _
  rw [← geom_sum₂_mul] at hsub
  obtain ⟨u,v,hu,hv,hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hsub
  obtain ⟨hd,_,hne'⟩ := factor_degree_five hfg
  rw [hprod] at hne' hd
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hd
  refine ⟨v.natDegree,(natDegree_le_of_dvd hv hne).trans hdeg,by omega,?_⟩
  rw [← hd,Nat.add_sub_cancel]
  exact geom_order hp' hc hu


/-- The small residues imply a divisibility constraint independent
of the power of two. Here x is either k or k+b and i is j or j+2. -/
private lemma short_product {x i : ℕ} (ht : 3*b*(a+2) < t)
    (hmod : (3:ZMod t)*2^r*b=c)
    (hx : 2*x < 3*b) (hi : i ≤ a+2) (hc : c ≤ a+1)
    (heq : (2:ZMod t)*2^r*x=i) : 3*b*i=2*c*x := by
  have h1 : 3*b*i < t := lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) ht
  have h2 : 2*c*x < t := by
    have h := Nat.mul_le_mul hx.le (show c ≤ a+2 by omega)
    rw [show 2*x*c=2*c*x by ring] at h
    exact lt_of_le_of_lt h ht
  have h : ((3*b*i:ℕ) : ZMod t)=((2*c*x:ℕ) : ZMod t) := by
    push_cast
    rw [← heq,← hmod]
    ring
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  unfold Nat.ModEq at hh
  rwa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hh

private lemma row_parameters (hp : p.Prime) (hp' : 10 < p) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a)) :
    ¬3 ∣ m ∧ evenCount m=2^r*b ∧ c ≤ a+1 ∧
    (3:ZMod (orderOf (5 : ZMod p)))*2^r*b=c := by
  let t := orderOf (5 : ZMod p)
  let : Fact p.Prime := ⟨hp⟩
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 5 (by omega)
  have ht : t ∣ p-1 := ZMod.orderOf_dvd_card_sub_one h5
  have hmul : a*(p-1)=m-a := by rw [Nat.mul_sub,mul_one,hm]
  have hma : a ≤ m := hm ▸ Nat.le_mul_of_pos_right _ hp.pos
  have hrow : 3*2^r*b = a*(p-1)+c := by omega
  have h : (3:ZMod t)*2^r*b=c := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod t) hrow
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right ht a),
      zero_add] at hcast
    simpa using hcast
  simp only [mul_assoc 3] at hr
  unfold evenCount
  exact ⟨by omega,by omega,by omega,h⟩


private lemma cancellation {x i : ℕ} (hcop : b.Coprime (2*c))
    (hpos : 0 < x) (hx : 2*x < 3*b) (heq : 3*b*i=2*c*x) : x=b ∧ 3 ∣ c := by
  have hbx := hcop.dvd_of_dvd_mul_left (show b ∣ 2*c*x by
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hge := Nat.le_of_dvd hpos hbx
  have he : x=b := by
    by_contra h
    have := Nat.le_of_dvd (show 0 < x-b by omega) (Nat.dvd_sub hbx (dvd_refl b))
    omega
  have hci : 3*i=2*c := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b by omega)
    rw [show 3*i*b=3*b*i by ring,heq,he]
  exact ⟨he,by omega⟩

private theorem cofactor_oriented (hp : p.Prime) (hp' : 10 < p) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (ht : 3*b*(a+2) < orderOf (5 : ZMod p)) (hcop : b.Coprime (2*c))
    (hfg : Q m=f*g) (hf : 2 ≤ f.natDegree) (hprof : Profile m r f g) :
    3 ∣ c ∧ f.eval 0 % 2 ≠ 0 ∧ f.natDegree=oddCount m-1 := by
  obtain ⟨_,he,hc,hmod⟩ := row_parameters hp hp' hm hr
  obtain ⟨u,v,I,J,_,_,hu,_,hd,_,⟨k,hk⟩,hbound,_,hv⟩ := hprof
  have hkb : 2*k+1 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [← he,show 2^r*(2*k+1)=u+2^r by rw [hk]; ring]
    exact hbound
  have ha : 0 < a := by
    by_contra! h
    rw [show a=0 by omega,zero_mul] at hm
    rcases hr with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [mul_assoc] at h1
      omega
    omega
  obtain ⟨j,hj,hjd,hdiv⟩ := cofactor_degree hp hp' ha hm hfg
  let t := orderOf (5 : ZMod p)
  have hcast : (f.natDegree : ZMod t)=j := by
    have h := (ZMod.natCast_eq_zero_iff _ t).mpr hdiv
    rwa [Nat.cast_sub hjd,sub_eq_zero] at h
  rcases hv with h|h
  · have hk' : 0 < k := by
      by_contra! hn
      rw [show k=0 by omega,mul_zero] at hk
      omega
    have hu' : (2:ZMod t)*2^r*k=j := by
      rw [← hcast,hd,h,add_zero,hk]
      push_cast
      rfl
    have hc' := cancellation hcop hk' (by omega)
      (short_product ht hmod (by omega) (by omega) hc hu')
    omega
  obtain ⟨s,hs,hd'⟩ : ∃ s : ℕ, s ≤ 2 ∧ f.natDegree+s=2*2^r*(k+b) := by
    unfold oddCount at h
    rw [mul_add,mul_assoc 2 (2^r) b]
    simp only [mul_assoc 3] at hr
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨2,le_rfl,by omega⟩
    exact ⟨0,by omega,by omega⟩
  have hu' : (2:ZMod t)*2^r*((k+b : ℕ) : ZMod t)=((j+s : ℕ) : ZMod t) := by
    rw [Nat.cast_add j s,← hcast,← Nat.cast_add,hd']
    push_cast
    rfl
  obtain ⟨hkb',hc'⟩ := cancellation hcop (show 0 < k+b by omega) (by omega)
    (short_product ht hmod (by omega) (by omega) hc hu')
  rw [show k=0 by omega,mul_zero] at hk
  refine ⟨hc',?_,by omega⟩
  intro hz
  have hz' : ((f.eval 0 : ℤ) : ZMod 2)=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using (Int.dvd_iff_emod_eq_zero.mpr hz)
  rw [← red_eval,hu,hk] at hz'
  simp at hz'


private lemma forced_residue (hm : m=a*p) (h : 3 ∣ c)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a)) :
    p%3=1 := by
  have hm' : m%3 = a%3*(p%3)%3 := by rw [hm,Nat.mul_mod]
  simp only [mul_assoc 3] at hr
  rcases hr with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [show a%3=2 by omega] at hm'
    omega
  rw [show a%3=1 by omega] at hm'
  omega

/-- For either sign, a sufficiently large order at one prime divisor
forces the prime to be 1 modulo 3 and leaves only an unshared split
of the indicated degree. -/
theorem cofactor_forced (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (ht : 3*b*(a+2) < orderOf (5 : ZMod p)) (hcop : b.Coprime (2*c))
    (hfg : Q m=f*g) (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
    p%3=1 ∧ ((f.eval 0 % 2 ≠ 0 ∧ f.natDegree=oddCount m-1) ∨
      (g.eval 0 % 2 ≠ 0 ∧ g.natDegree=oddCount m-1)) := by
  obtain ⟨h3,he,_,_⟩ := row_parameters hp hp' hm hr
  have hm' : 10 < m := by rw [hm]; exact lt_of_lt_of_le hp' (Nat.le_mul_of_pos_left _ ha)
  rcases oriented_profile hm' h3 hfg (show 2^r ∣ evenCount m from ⟨b,he⟩) with h|h
  · obtain ⟨hc,H⟩ := cofactor_oriented hp hp' hm hr ht hcop hfg hf h
    exact ⟨forced_residue hm hc hr,Or.inl H⟩
  obtain ⟨hc,H⟩ := cofactor_oriented hp hp' hm hr ht hcop (hfg.trans (mul_comm _ _)) hg h
  exact ⟨forced_residue hm hc hr,Or.inr H⟩

/-- A single prime divisor p ≡ 2 mod 3 suffices under the cofactor bound. -/
theorem cofactor_criterion (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (ht : 3*b*(a+2) < orderOf (5 : ZMod p)) (hcop : b.Coprime (2*c))
    (hres : p%3=2) : Irreducible (Q m) := by
  have hm' : 10 < m := by rw [hm]; exact lt_of_lt_of_le hp' (Nat.le_mul_of_pos_left _ ha)
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [(Q_monic _).2];omega), ?_⟩
  intro f g hfg
  by_contra! hnu
  have hf := degree_at_least_two (by omega) hfg hnu.1
  have hg := degree_at_least_two (by omega) (hfg.trans (mul_comm _ _)) hnu.2
  have := (cofactor_forced hp hp' ha hm hr ht hcop hfg hf hg).1
  omega

/-- An explicit threshold independent of the order. -/
theorem cofactor_order_large (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (hs : 8*b*(a+2) ≤ r) : 3*b*(a+2) < orderOf (5 : ZMod p) := by
  let u := b*(a+2)
  let t := orderOf (5 : ZMod p)
  let : Fact p.Prime := ⟨hp⟩
  have hm' : 10 < m := by rw [hm]; exact lt_of_lt_of_le hp' (Nat.le_mul_of_pos_left _ ha)
  have hb : 0 < b := by
    by_contra! h
    simp [show b=0 by omega] at hr
    omega
  have hu : a < u :=
    lt_of_lt_of_le (by omega : a < a+2) (Nat.le_mul_of_pos_left _ hb)
  have hlarge : a*5^(3*u) ≤ m := by
    have h₁ : a*5^(3*u) < 2^(8*u) := calc
      a*5^(3*u) < 2^u*5^(3*u) :=
        Nat.mul_lt_mul_of_pos_right (hu.trans u.lt_two_pow_self) (by positivity)
      _ = (2*5^3)^u := by rw [mul_pow,pow_mul 5 3 u]
      _ ≤ 2^(8*u) := by
        rw [pow_mul 2 8 u]
        exact Nat.pow_le_pow_left (by decide : 2*5^3 ≤ 2^8) u
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 8*u ≤ r by rw [mul_assoc 8] at hs; exact hs)
    have h₃ : 3*2^r ≤ 3*2^r*b := Nat.le_mul_of_pos_right _ hb
    omega
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 5 (by omega)
  have hpos : 0 < t := by
    have ho := orderOf_pos (Units.mk0 (5 : ZMod p) h5)
    rw [← orderOf_units] at ho
    exact ho
  have hpow : 1 < 5^t := one_lt_pow₀ (by decide) hpos.ne'
  have hh : ((1:ℕ) : ZMod p) = ((5^t : ℕ) : ZMod p) := by simp [t]
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)
  have hlt : p < 5^t := by have := Nat.le_of_dvd (by omega) hd; omega
  rw [hm] at hlarge
  have hgt := lt_of_le_of_lt (Nat.le_of_mul_le_mul_left hlarge ha) hlt
  rw [mul_assoc 3]
  exact lt_of_not_ge fun h => hgt.not_ge (Nat.pow_le_pow_right (by decide) h)

/-- Either scaled dyadic progression is covered beyond an explicit
threshold for primes 2 mod 3 with the stated cofactor condition. -/
theorem cofactor_tail (hp : p.Prime) (hp' : 10 < p) (ha : 0 < a) (hm : m=a*p)
    (hr : (m+1=3*2^r*b ∧ c=a+1) ∨ (m=3*2^r*b+1 ∧ c+1=a))
    (hs : 8*b*(a+2) ≤ r) (hcop : b.Coprime (2*c)) (hres : p%3=2) :
    Irreducible (Q m) :=
  cofactor_criterion hp hp' ha hm hr (cofactor_order_large hp hp' ha hm hr hs) hcop hres

end FibRoot.Triples.Gap
