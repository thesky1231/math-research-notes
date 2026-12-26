import FibPrimeDegree

/-!
# Two extra prime families for the positive Fibonomial rows
-/

namespace FibRoot.Triples.Gap

open Polynomial

local instance five_extra : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma no_middle {m r : ℕ} (hm : 11 < m) (hp : m.Prime)
    (he : evenCount m=2^r)
    (hex : ¬ (orderOf (5 : ZMod m) ∣ oddCount m-1 ∨
      orderOf (5 : ZMod m) ∣ oddCount m-1-1)) : Irreducible (Q m) := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [(Q_monic _).2];omega), ?_⟩
  intro f g h
  by_contra! hnu
  have h' := h.trans (mul_comm _ _)
  have h₁ := degree_at_least_two (by omega) h hnu.1
  have h₂ := degree_at_least_two (by omega) h' hnu.2
  have h3 : ¬3 ∣ m := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hx | hx <;> omega
  have hz := no_common_zero r he h
  rcases forced_pair (by omega) h3 h h₁ h₂ hz with ⟨hf,_⟩ | ⟨hg,_⟩
  · apply hex
    rw [← hf]
    exact degree_restriction (by omega) hp h
  apply hex
  rw [← hg]
  exact degree_restriction (by omega) hp h'

private lemma order_bound {m : ℕ} (hm : 11 < m) (hp : m.Prime) :
    orderOf (5 : ZMod m) ∣ m-1 := by
  let : Fact m.Prime := ⟨hp⟩
  have h : (5 : ZMod m) ≠ 0 := by
    simpa using ZMod.prime_ne_zero m 5 (by omega)
  exact ZMod.orderOf_dvd_card_sub_one h

private lemma div_five_pow {m k : ℕ} (ho : orderOf (5 : ZMod m) ∣ k) :
    m ∣ 5^k-1 := by
  have h := orderOf_dvd_iff_pow_eq_one.mp ho
  have h' : ((1 : ℕ) : ZMod m) = ((5^k : ℕ) : ZMod m) := by simpa using h.symm
  exact (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^k)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h')

private lemma not_twentyfour (r : ℕ) : 2^r ≠ 24 := by
  by_cases h : r ≤ 4
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ r)
  omega

private lemma not_ten (r : ℕ) : 2^r ≠ 10 := by
  by_cases h : r ≤ 3
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ r)
  omega

/-- A prime half-degree one below three times a power of two. -/
theorem prime_minus {m r : ℕ} (hm : 11 < m) (hp : m.Prime) (hr : m+1=3*2^r) :
    Irreducible (Q m) := by
  have he : evenCount m=2^r := by unfold evenCount; omega
  apply no_middle hm hp he
  have hd := order_bound hm hp
  have hO : oddCount m+1 = 2 * 2^r := by unfold oddCount; omega
  rintro (h | h)
  · have ht : orderOf (5 : ZMod m) ∣ 2 := by
      have h₁ := dvd_mul_of_dvd_right hd 2
      have h₂ := dvd_mul_of_dvd_right h 3
      rw [show 2=2*(m-1)-3*(oddCount m-1) by omega]
      exact Nat.dvd_sub h₁ h₂
    have hv := div_five_pow ht
    rw [show 5^2-1=2^3*3 by decide] at hv
    rcases hp.dvd_mul.mp hv with h'|h'
    · have := Nat.le_of_dvd (by decide : 0 < 2^3) h'
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) h'
    omega
  have ht : orderOf (5 : ZMod m) ∣ 5 := by
    have h₁ := dvd_mul_of_dvd_right hd 2
    have h₂ := dvd_mul_of_dvd_right h 3
    have hx : 2*(m-1)-3*(oddCount m-1-1) = 5 := by omega
    have hh := Nat.dvd_sub h₁ h₂
    rw [hx] at hh
    exact hh
  have hv := div_five_pow ht
  rw [show 5^5-1=4*11*71 by decide] at hv
  rcases hp.dvd_mul.mp hv with h'|h'
  · rcases hp.dvd_mul.mp h' with x|x
    · have := Nat.le_of_dvd (by decide : 0 < 4) x
      omega
    have := Nat.le_of_dvd (by decide : 0 < 11) x
    omega
  rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp h' with h'|h'
  · omega
  exact not_twentyfour r (by omega)

/-- A prime half-degree one above three times a power of two,
with order of 5 divisible by three. -/
theorem prime_plus {m r : ℕ} (hm : 11 < m) (hp : m.Prime)
    (hr : m=3*2^r+1) (h3 : 3 ∣ orderOf (5 : ZMod m)) :
    Irreducible (Q m) := by
  have he : evenCount m=2^r := by unfold evenCount; omega
  apply no_middle hm hp he
  have hd := order_bound hm hp
  have hO : oddCount m = 2 * 2^r+1 := by unfold oddCount; omega
  rintro (h | h)
  · have hv := dvd_trans h3 h
    rw [show oddCount m - 1 = 2^(r+1) by rw [pow_succ];omega] at hv
    exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hv)
  have ht : orderOf (5 : ZMod m) ∣ 3 := by
    have h₁ := dvd_mul_of_dvd_right hd 2
    have h₂ := dvd_mul_of_dvd_right h 3
    have hx : 2*(m-1)-3*(oddCount m-1-1) = 3 := by omega
    have hh := Nat.dvd_sub h₁ h₂
    rw [hx] at hh
    exact hh
  have hv := div_five_pow ht
  rw [show 5^3-1=4*31 by decide] at hv
  rcases hp.dvd_mul.mp hv with h'|h'
  · have := Nat.le_of_dvd (by decide : 0 < 4) h'
    omega
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp h' with h'|h'
  · omega
  exact not_ten r (by omega)

end FibRoot.Triples.Gap
