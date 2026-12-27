import FibBinaryFactors
import Mathlib.Tactic.NormNum.Prime

/-!
# Combining the binary and five-element projections

The two multiplicative-order conditions refer to different primes.
The binary one controls the number of possible exponents. The
five-element one then gives a complementary bound at the half-degree.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial

variable {m e b d j t k I J c v : ℕ}

/-- Transfer the order restriction from the binary divisor degree to
the complementary small parameter I. -/
lemma index_product (hm : 3*e*b=m-1+c) (hc : c ≤ 2) (he : 0 < e)
    (hd : d=2*e*k+v) (hv : v=0 ∨ 3*v+c=2*(m-1))
    (hIJ : 2*k*I+J=b*J) (hJI : J ≤ I) (hJ : 0 < J)
    (hj : j ≤ 1) (hjd : j ≤ d) (hto : t ∣ m-1) (ht : t ∣ d-j) :
    t ≤ (3*e+3)*I := by
  obtain ⟨δ,w,hδ,hw⟩ : ∃ δ w : ℕ, δ ≤ c ∧ 3*v+δ=(m-1)*w := by
    rcases hv with h|h
    · exact ⟨0,0,Nat.zero_le _,by rw [h];ring⟩
    exact ⟨c,2,le_rfl,by omega⟩
  let q := (3*e-c)*J+(3*j+δ)*I
  have hpos : 0 < q := Nat.add_pos_left
    (Nat.mul_pos (by omega : 0 < 3*e-c) hJ) _
  have hupper : q ≤ (3*e+3)*I := by
    unfold q
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hJI) _)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have heq : 3*(d-j)*I+q+c*J=(m-1)*(J+w*I)+c*J := calc
    _ = 3*((d-j)+j)*I+((3*e-c)+c)*J+δ*I := by unfold q; ring
    _ = 3*e*(2*k*I+J)+(3*v+δ)*I := by
      rw [Nat.sub_add_cancel hjd,Nat.sub_add_cancel (by omega : c ≤ 3*e),hd]
      ring
    _ = (3*e*b)*J+((m-1)*w)*I := by rw [hIJ,hw];ring
    _ = _ := by rw [hm];ring
  have hq : t ∣ q := by
    have hmul := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht 3) I
    have hs := Nat.dvd_sub (dvd_mul_of_dvd_left hto (J+w*I)) hmul
    rwa [← Nat.add_right_cancel heq,Nat.add_sub_cancel_left] at hs
  exact (Nat.le_of_dvd hpos hq).trans hupper

private lemma prime_power_minus {m n : ℕ} (ho : orderOf (5 : ZMod m) ∣ n) :
    m ∣ 5^n-1 := by
  have h := orderOf_dvd_iff_pow_eq_one.mp ho
  have h' : ((1:ℕ) : ZMod m)=((5^n:ℕ) : ZMod m) := by simpa using h.symm
  exact (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^n)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h')

/-- When twice the local degree is b-1, the prime half-degree 6b-1
would force the order to divide 2, 3, 4 or 7. -/
private lemma six_minus_one (hm : 10 < m) (hp : m.Prime) (hb : m+1=6*b)
    (hk : 2*k+1=b) (hd : d=4*k+v) (hv : v=0 ∨ v=m-(m+1)/3-1)
    (hj : j ≤ 1) (ht : orderOf (5 : ZMod m) ∣ m-1)
    (ho : orderOf (5 : ZMod m) ∣ d-j) : False := by
  have h4 (h : orderOf (5 : ZMod m) ∣ 4) : False := by
    have hdiv := prime_power_minus h
    rw [show 5^4-1=2^4*3*13 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h₁|h₁
    · rcases hp.dvd_mul.mp h₁ with h₂|h₂
      · have := hp.dvd_of_dvd_pow h₂
        have := Nat.le_of_dvd (by decide : 0 < 2) this
        omega
      have := Nat.le_of_dvd (by decide : 0 < 3) h₂
      omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h₁ with h'|h' <;> omega
  have h37 {q : ℕ} (hq : q.Prime) (hres : q%6=1) (hdiv : m ∣ 4*q) : False := by
    rcases hp.dvd_mul.mp hdiv with h'|h'
    · have := Nat.le_of_dvd (by decide : 0 < 4) h'
      omega
    rcases (Nat.dvd_prime hq).mp h' with h''|h'' <;> omega
  rcases hv with h|h
  · have hn := Nat.dvd_sub ht (dvd_mul_of_dvd_right ho 3)
    rcases (show j=0 ∨ j=1 by omega) with h'|h'
    · rw [show m-1-3*(d-j)=4 by omega] at hn
      exact h4 hn
    rw [show m-1-3*(d-j)=7 by omega] at hn
    have hdiv := prime_power_minus hn
    rw [show 5^7-1=4*19531 by decide] at hdiv
    exact h37 (by norm_num : Nat.Prime 19531) (by decide) hdiv
  have hn := Nat.dvd_sub ht ho
  rcases (show j=0 ∨ j=1 by omega) with h'|h'
  · rw [show m-1-(d-j)=2 by omega] at hn
    exact h4 (dvd_trans hn (by decide))
  rw [show m-1-(d-j)=3 by omega] at hn
  have hdiv := prime_power_minus hn
  rw [show 5^3-1=4*31 by decide] at hdiv
  exact h37 (by decide : Nat.Prime 31) (by decide) hdiv

theorem index_result :
  ∀ m e b k v d h I : ℕ, 10 < m → m.Prime → 0 < e →
    (m+1=3*e*b ∨ m=3*e*b+1) → 0 < k → 2*k < b →
    (v=0 ∨ v=m-(m+1)/3-1) → d=2*e*k+v →
    (∃ j : ℕ, j ≤ 1 ∧ j ≤ d ∧ orderOf (5 : ZMod m) ∣ d-j) →
    h ∣ 2*k → b-1=h*I →
    orderOf (5 : ZMod m) ≤ (3*e+3)*I ∧
    ((m+1=6*b ∧ (I=1 ∨ (I=2 ∧ Odd h))) → False) := by
  intro m e b k v d h I hm hp he hr hk hkb hv hd hco h2 hI
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
  have ht := ZMod.orderOf_dvd_card_sub_one h5
  obtain ⟨j,hj,hjd,ho⟩ := hco
  obtain ⟨J,hJ⟩ := h2
  have hpos : 0 < h := by
    by_contra! h'
    rw [show h=0 by omega,zero_mul] at hJ
    omega
  have hpJ : 0 < J := by
    by_contra! h'
    rw [show J=0 by omega,mul_zero] at hJ
    omega
  have hJI : J ≤ I := Nat.le_of_mul_le_mul_left (by omega : h*J ≤ h*I) hpos
  have hIJ : 2*k*I+J=b*J := by
    rw [hJ,show h*J*I=h*I*J by ring,← hI,← Nat.succ_mul,show (b-1).succ=b by omega]
  constructor
  · rcases hr with h|h
    · apply index_product (c:=2) (by omega : 3*e*b=m-1+2) (by decide) he hd _ hIJ hJI hpJ hj hjd ht ho
      rw [mul_assoc] at h
      omega
    apply index_product (c:=0) (by omega : 3*e*b=m-1+0) (by decide) he hd _ hIJ hJI hpJ hj hjd ht ho
    rw [mul_assoc] at h
    omega
  rintro ⟨hm6,hindex⟩
  have he2 : e=2 := by
    have heq : 3*e*b=6*b := by
      rcases hr with h|h
      · omega
      rw [mul_assoc] at h
      omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) heq
    omega
  have heq : 2*k+1=b := by
    have hje : J=I := by
      rcases hindex with h1|⟨h2,hh⟩
      · omega
      by_contra hn
      rw [show J=1 by omega,mul_one] at hJ
      rw [Nat.odd_iff] at hh
      omega
    rw [hje] at hJ
    omega
  rw [he2] at hd
  exact six_minus_one hm hp hm6 heq hd hv hj ht ho



variable {r h : ℕ}

private lemma unshared_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*e*b)
    (hd : d=m-(m+1)/3-1) (hj : j ≤ 1)
    (ho : orderOf (5 : ZMod m) ∣ d-j) : m=11 ∨ m=71 := by
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
  have ht := ZMod.orderOf_dvd_card_sub_one h5
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right ht 2) (dvd_mul_of_dvd_right ho 3)
  rw [mul_assoc] at hr
  rcases (show j=0 ∨ j=1 by omega) with h0|h1
  · rw [show 2*(m-1)-3*(d-j)=2 by omega] at h
    have hdiv := prime_power_minus h
    rw [show 5^2-1=4*6 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4|h6
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have := Nat.le_of_dvd (by decide : 0 < 6) h6
    omega
  rw [show 2*(m-1)-3*(d-j)=5 by omega] at h
  have hdiv := prime_power_minus h
  rw [show 5^5-1=4*11*71 by decide] at hdiv
  rcases hp.dvd_mul.mp hdiv with h44|h71
  · rcases hp.dvd_mul.mp h44 with h4|h11
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11).resolve_left hp.ne_one)
  exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 71)).mp h71).resolve_left hp.ne_one)

/-- The complementary large-order criterion below the dyadic center. -/
theorem binary_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=3*2^r*b)
    (hb : Odd b) (h11 : m ≠ 11) (h71 : m ≠ 71)
    (ht : ∀ p : ℕ, p.Prime → p ∣ b → h ∣ orderOf (2 : ZMod p))
    (hI : b-1=h*I) (ho : (3*2^r+3)*I < orderOf (5 : ZMod m)) :
    Irreducible (Q m) := by
  have he : evenCount m=2^r*b := by rw [mul_assoc] at hr;unfold evenCount;omega
  by_contra hn
  obtain ⟨d,k,v,hd,hkb,hv,hdv,hbin,hco⟩ := binary_degree_options hm hp he hb hn
  have hk : 0 < k := by
    by_contra! hk0
    rw [show k=0 by omega,mul_zero] at hdv
    obtain ⟨j,hj,_,h⟩ := hco
    unfold oddCount evenCount at hv
    exact (unshared_minus hm hp hr (by omega : d=m-(m+1)/3-1) hj h).elim h11 h71
  exact ho.not_ge (index_result m _ b k v d h I hm hp (Nat.two_pow_pos r)
    (Or.inl hr) hk hkb hv hdv hco (hbin h ht) hI).1

/-- The complementary criterion above the dyadic center requires the
additional cubic-residue obstruction at the prime half-degree. -/
theorem binary_plus (hm : 10 < m) (hp : m.Prime) (hr : m=3*2^r*b+1)
    (hb : Odd b) (ht : ∀ p : ℕ, p.Prime → p ∣ b → h ∣ orderOf (2 : ZMod p))
    (hI : b-1=h*I) (ho : (3*2^r+3)*I < orderOf (5 : ZMod m))
    (hnc : ¬ orderOf (5 : ZMod m) ∣ 2^r*b) : Irreducible (Q m) := by
  have he : evenCount m=2^r*b := by rw [mul_assoc] at hr;unfold evenCount;omega
  by_contra hn
  obtain ⟨d,k,v,hd,hkb,hv,hdv,hbin,hco⟩ := binary_degree_options hm hp he hb hn
  have hk : 0 < k := by
    by_contra! hk0
    rw [show k=0 by omega,mul_zero] at hdv
    obtain ⟨j,hj,_,h⟩ := hco
    let : Fact m.Prime := ⟨hp⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
    have hmo := ZMod.orderOf_dvd_card_sub_one h5
    rw [mul_assoc] at hr
    unfold oddCount at hv
    rcases (show j=0 ∨ j=1 by omega) with h0|h1
    · apply hnc
      have h' := Nat.dvd_sub hmo h
      rwa [show m-1-(d-j)=2^r*b by omega] at h'
    have h' := Nat.dvd_sub (dvd_mul_of_dvd_right hmo 2) (dvd_mul_of_dvd_right h 3)
    rw [show 2*(m-1)-3*(d-j)=3 by omega] at h'
    have hdiv := prime_power_minus h'
    rw [show 5^3-1=4*31 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4|h31
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have h31' := ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp h31).resolve_left hp.ne_one
    rw [show d-j=19 by omega,h31'] at h
    exact (by decide : (5 : ZMod 31)^19 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ho.not_ge (index_result m _ b k v d h I hm hp (Nat.two_pow_pos r)
    (Or.inr hr) hk hkb hv hdv hco (hbin h ht) hI).1


/-- A pair of odd primes b and m=6b-1 suffices when 4 has
maximal possible order modulo b. -/
theorem prime_six_minus (hm : 10 < m) (hp : m.Prime) (hr : m+1=6*b)
    (hb : b.Prime) (hodd : Odd b)
    (ho : 2*orderOf (4 : ZMod b)=b-1) : Irreducible (Q m) := by
  have he : evenCount m=2^1*b := by unfold evenCount; omega
  by_contra hn
  obtain ⟨d,k,v,hd,hkb,hv,hdv,hbin,j,hj,_,hco⟩ := binary_degree_options hm hp he hodd hn
  have hk : 0 < k := by
    by_contra! hk0
    rw [show k=0 by omega,mul_zero] at hdv
    unfold oddCount evenCount at hv
    have h := unshared_minus hm hp (e:=2) (b:=b) (by omega)
      (by omega : d=m-(m+1)/3-1) hj hco
    rw [Nat.odd_iff] at hodd
    omega
  have h2 : orderOf (2 : ZMod b) ∣ 2*k := by
    apply hbin
    intro q hq hq'
    have hqb := ((Nat.dvd_prime hb).mp hq').resolve_left hq.ne_one
    rw [hqb]
  have h4 : orderOf (4 : ZMod b) ∣ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (4 : ZMod b) = 2^2 by norm_num,← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp h2
  have hmax := Nat.le_of_dvd hk h4
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using ZMod.prime_ne_zero m 5 (by omega)
  exact six_minus_one hm hp hr (by omega : 2*k+1=b) hdv hv hj
    (ZMod.orderOf_dvd_card_sub_one h5) hco

/-- Here the order of five is only 25, whereas 4 has order 33 modulo 67. -/
theorem example_401 : Irreducible (Q 401) := by
  apply prime_six_minus (b:=67) (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide)
  have hd : orderOf (4 : ZMod 67) ∣ 33 := orderOf_dvd_iff_pow_eq_one.mpr (by decide +kernel)
  have he : orderOf (4 : ZMod 67)=33 := by
    have h1 : ¬ orderOf (4 : ZMod 67) ∣ 3 := fun h =>
      (by decide : (4 : ZMod 67)^3 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
    have h2 : ¬ orderOf (4 : ZMod 67) ∣ 11 := fun h =>
      (by decide +kernel : (4 : ZMod 67)^11 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
    have hsmall : ∀ d : Fin 34, d.val ∣ 33 → ¬d.val ∣ 3 → ¬d.val ∣ 11 → d.val=33 := by decide
    exact hsmall ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 33) hd)⟩ hd h1 h2
  rw [he]

end FibRoot.Triples.Gap
