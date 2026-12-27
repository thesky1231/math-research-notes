import FibScaledPrimes

/-!
# The minus-sign criterion with odd multiplier at most 43

Only arithmetic on natural numbers is checked by computation. The
theorem for all r combines this check with the analytic bound.
-/

namespace FibRoot.Triples.Gap

private def exponentOK (m b k : ℕ) : Bool :=
  ((k == 0) || ((5^(4*k)-1) % m != 0 && (5^(3*b-4*k)-1) % m != 0)) &&
  (5^(2*b-4*k)-1) % m != 0 && (5^(5*b-4*k)-1) % m != 0

private def indexOK (b r : ℕ) : Bool :=
  let m := 3*(1 <<< r)*b-1
  r == 0 || m ≤ 10 || m == 11 || m == 71 ||
  m % 7 == 0 || m % 11 == 0 || m % 13 == 0 ||
  (List.range ((b+1)/2)).all (exponentOK m b)

private def multiplierOK (b : ℕ) : Bool :=
  (List.range (12*b)).all (indexOK b)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma certified :
    (List.range 22).all (fun i => multiplierOK (2*i+1)) = true := by
  decide +kernel

private lemma excludes {m j : ℕ} (h : (5^j-1) % m ≠ 0) :
    ¬ orderOf (5 : ZMod m) ∣ j := by
  intro ho
  have hh : ((1:ℕ) : ZMod m) = ((5^j : ℕ) : ZMod m) := by
    simpa using (orderOf_dvd_iff_pow_eq_one.mp ho).symm
  have hpos : 1 ≤ 5^j := Nat.succ_le_of_lt (by positivity)
  apply h
  exact Nat.mod_eq_zero_of_dvd
    ((Nat.modEq_iff_dvd' hpos).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh))

private lemma check_at {m r b k : ℕ} (hm : 10 < m) (hp : m.Prime)
    (h11 : m ≠ 11) (h71 : m ≠ 71)
    (hr : m+1=3*2^r*b) (hb : Odd b) (hsize : b ≤ 43)
    (hs : r < 12*b) (hk : 2*k < b) :
    exponentOK m b k = true := by
  have h0 : r ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hr
    have ho := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at ho hb
    omega
  have h1 : m % 7 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h'|h' <;> omega
  have h2 : m % 11 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h'|h' <;> omega
  have h3 : m % 13 ≠ 0 := by
    intro h
    rw [mul_assoc] at hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h'|h' <;> omega
  have hmul : multiplierOK b = true := by
    obtain ⟨i,rfl⟩ := hb
    exact List.all_eq_true.mp certified i (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp hmul r (List.mem_range.mpr hs)
  have heq : 3*(1 <<< r)*b-1=m := by rw [Nat.shiftLeft_eq,one_mul,← hr];omega
  simp only [indexOK,heq] at hi
  simp [h0,hm.not_ge,h11,h71,h1,h2,h3] at hi
  exact hi k (by omega)

/-- Every prime half-degree m with odd part of (m+1)/3 at most 43,
apart from the two finite inputs 11 and 71, satisfies the conjectured
irreducibility for the integral trace polynomial. -/
theorem scaled_minus_43 {m r b : ℕ} (hm : 10 < m) (hp : m.Prime)
    (hr : m+1=3*2^r*b) (hb : Odd b) (hsize : b ≤ 43)
    (h11 : m ≠ 11) (h71 : m ≠ 71) : Irreducible (Q m) := by
  by_cases hs : 12*b ≤ r
  · exact scaled_minus_tail hm hp hr hs
  by_contra hn
  obtain ⟨k,hk,h⟩ := scaled_minus_obstruction hm hp hr hn
  have he := check_at hm hp h11 h71 hr hb hsize (by omega) hk
  simp only [exponentOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at he
  rcases he with ⟨⟨h1,h2⟩,h3⟩
  rcases h with ⟨hk',h⟩ | (h|h)
  · have hh := h1.resolve_left hk'.ne'
    exact h.elim (excludes hh.1) (excludes hh.2)
  · exact excludes h2 h
  exact excludes h3 h

end FibRoot.Triples.Gap
