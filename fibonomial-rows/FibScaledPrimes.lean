import FibPrimeDegree

/-!
# Scaled dyadic criteria for prime half-degrees

Write m = 3 * 2^r * b ± 1. For the minus sign there are four
short possible multiples of the order of five, all bounded by 5b.
For the plus sign divisibility of that order by 6b suffices when b is odd.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial

variable {m r b e d k t : ℕ}

/-- The possible degrees of one oriented non-unit factor. -/
lemma scaled_degree_options (hm : 10 < m) (hp : m.Prime) (hr : evenCount m=2^r*b)
    (hn : ¬ Irreducible (Q m)) :
    ∃ d k : ℕ, 0 < d ∧ Even d ∧ 2*k < b ∧
      (d = 2*2^r*k ∨ d = 2*2^r*k+(oddCount m-1)) ∧
      (orderOf (5 : ZMod m) ∣ d ∨ orderOf (5 : ZMod m) ∣ d-1) := by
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
  obtain ⟨u,v,i,j,_,_,_,_,hD,_,⟨k,hk⟩,hb,he,hv⟩ := hprof
  have hd := degree_at_least_two (by omega) hFG hF
  have hkb : 2*k+1 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [← hr,show 2^r*(2*k+1)=u+2^r by rw [hk]; ring]
    exact hb
  refine ⟨F.natDegree,k,by omega,he,by omega,?_,degree_restriction hm hp hFG⟩
  omega

private lemma short_orders (hr : m+1=3*e*b) (ht : t ∣ m-1) (hm : 1 ≤ m)
    (hd : 0 < d) (hk : 2*k < b) (hcase : d=2*e*k ∨ d+2=2*e*(k+b))
    (hdiv : t ∣ d ∨ t ∣ d-1) :
    (0 < k ∧ (t ∣ 4*k ∨ t ∣ 3*b-4*k)) ∨ (t ∣ 2*b-4*k ∨ t ∣ 5*b-4*k) := by
  have hmod : (3 : ZMod t)*e*b=2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod t) (show 3*e*b=m-1+2 by omega)
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr ht,zero_add] at h
    simpa using h
  have hdmod : (d : ZMod t)=0 ∨ (d : ZMod t)=1 := by
    rcases hdiv with h|h
    · exact Or.inl ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub hd,Nat.cast_one,sub_eq_zero] at h'
    exact Or.inr h'
  rcases hcase with h|h
  · refine Or.inl ⟨?_,?_⟩
    · by_contra! hn
      rw [show k=0 by omega,mul_zero] at h
      omega
    have hcast : (d : ZMod t)=2*e*k := by
      simpa using congrArg (Nat.cast : ℕ → ZMod t) h
    rcases hdmod with hx|hx
    · left
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination 3*(b : ZMod t)*(hx-hcast) - 2*(k : ZMod t)*hmod
    right
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 4*k ≤ 3*b)]
    push_cast
    linear_combination 3*(b : ZMod t)*(hcast-hx) + 2*(k : ZMod t)*hmod
  have hcast : (d : ZMod t)+2=2*e*(k+b) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod t) h
  rcases hdmod with hx|hx
  · right
    left
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 4*k ≤ 2*b)]
    push_cast
    linear_combination 3*(b : ZMod t)*(hcast-hx) + 2*((k : ZMod t)+b)*hmod
  right
  right
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 4*k ≤ 5*b)]
  push_cast
  linear_combination 3*(b : ZMod t)*(hcast-hx) + 2*((k : ZMod t)+b)*hmod


/-- Every composite splitting at a prime with m+1=3·2^r·b supplies
a short multiple of the order of five. Here b need not be odd. -/
theorem scaled_minus_obstruction (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (hn : ¬ Irreducible (Q m)) :
    ∃ k : ℕ, 2*k < b ∧
      ((0 < k ∧ (orderOf (5 : ZMod m) ∣ 4*k ∨ orderOf (5 : ZMod m) ∣ 3*b-4*k)) ∨
       (orderOf (5 : ZMod m) ∣ 2*b-4*k ∨ orderOf (5 : ZMod m) ∣ 5*b-4*k)) := by
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
  have ht := ZMod.orderOf_dvd_card_sub_one h5
  have he : evenCount m=2^r*b := by
    rw [mul_assoc] at hr
    unfold evenCount
    omega
  obtain ⟨d,k,hd,_,hk,hcase,hdiv⟩ := scaled_degree_options hm hp he hn
  refine ⟨k,hk,short_orders hr ht (by omega) hd hk ?_ hdiv⟩
  rcases hcase with h|h
  · exact Or.inl h
  right
  have hO : oddCount m+1=2*(2^r*b) := by rw [mul_assoc 3] at hr; unfold oddCount; omega
  rw [h,mul_add,mul_assoc 2 (2^r) b]
  omega

theorem scaled_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (ho : 5*b < orderOf (5 : ZMod m)) : Irreducible (Q m) := by
  by_contra hn
  obtain ⟨k,hk,h⟩ := scaled_minus_obstruction hm hp hr hn
  rcases h with ⟨hk',h|h⟩ | (h|h) <;>
    have := Nat.le_of_dvd (by omega) h <;> omega

/-- With b odd, an even order rules out both of the odd candidates. -/
theorem scaled_minus_even (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (hb : Odd b) (he : Even (orderOf (5 : ZMod m)))
    (ho : 2*b < orderOf (5 : ZMod m)) : Irreducible (Q m) := by
  by_contra hn
  obtain ⟨k,hk,h⟩ := scaled_minus_obstruction hm hp hr hn
  rw [Nat.odd_iff] at hb
  have he' := even_iff_two_dvd.mp he
  rcases h with ⟨hk',h|h⟩ | (h|h) <;>
    have := Nat.le_of_dvd (by omega) h <;>
    have := dvd_trans he' h <;> omega

/-- At primes one above 3·2^r·b, divisibility of the order by 6b
with b odd rules out both possible orientations. -/
theorem scaled_plus (hm : 10 < m) (hp : m.Prime) (hr : m=3*2^r*b+1)
    (hb : Odd b) (ho : 6*b ∣ orderOf (5 : ZMod m)) : Irreducible (Q m) := by
  have he : evenCount m=2^r*b := by
    rw [mul_assoc] at hr
    unfold evenCount
    omega
  by_contra hn
  obtain ⟨d,k,hd,hde,hk,hcase,hdiv⟩ := scaled_degree_options hm hp he hn
  have hfull : 6*b ∣ d := by
    rcases hdiv with h|h
    · exact dvd_trans ho h
    have h2 := dvd_trans (show 2 ∣ 6*b from ⟨3*b,by omega⟩) (dvd_trans ho h)
    rw [Nat.even_iff] at hde
    omega
  have hcop : Nat.Coprime (3*b) (2*2^r) := by
    rw [← pow_succ']
    exact (Nat.coprime_two_right.mpr (Odd.mul (by decide : Odd 3) hb)).pow_right _
  have h3 : 3*b ∣ d := dvd_trans (by exact ⟨2,by omega⟩) hfull
  rcases hcase with h|h
  · have hk' : 0 < k := by
      by_contra! hn'
      rw [show k=0 by omega,mul_zero] at h
      omega
    rw [h] at h3
    have := Nat.le_of_dvd hk' (hcop.dvd_of_dvd_mul_left h3)
    omega
  have hO : oddCount m-1=2*2^r*b := by
    rw [mul_assoc 3] at hr
    unfold oddCount
    rw [mul_assoc]
    omega
  rw [h,hO,← mul_add] at h3
  have := Nat.le_of_dvd (by omega : 0 < k+b) (hcop.dvd_of_dvd_mul_left h3)
  omega


private lemma power_bound (hm : 10 < m) (hp : m.Prime) :
    m < 5^orderOf (5 : ZMod m) := by
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
  have ho := orderOf_pos (Units.mk0 (5 : ZMod m) h5)
  rw [← orderOf_units] at ho
  have hh : ((1:ℕ) : ZMod m) = ((5^orderOf (5 : ZMod m) : ℕ) : ZMod m) := by
    simp
  have hpos : 1 < 5^orderOf (5 : ZMod m) := one_lt_pow₀ (by decide) (by simpa using ho.ne')
  have hx := (Nat.modEq_iff_dvd' hpos.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)
  have := Nat.le_of_dvd (by omega) hx
  omega

/-- For any fixed positive b the criterion holds throughout the tail,
without a separate check on the multiplicative order. -/
theorem scaled_minus_tail (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (ht : 12*b ≤ r) : Irreducible (Q m) := by
  apply scaled_minus hm hp hr
  have hb : 0 < b := by
    by_contra! h
    rw [show b=0 by omega,mul_zero] at hr
    omega
  have hpow : (5:ℕ)^(5*b) < 2^(12*b) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hb.ne'
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hv : 3*2^r ≤ 3*2^r*b := Nat.le_mul_of_pos_right _ hb
  have hm' := power_bound hm hp
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < 5) hn
  omega

end FibRoot.Triples.Gap
