import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Two-sided CRT windows for bounded signed squares

This file proves the modular estimates in Section 1 of the signed-square
cutoff note for OEIS A390380. The arguments work for coprime odd moduli
without requiring primality or squarefreeness.

The small-modulus parity test and the no-wrap argument are adapted from
the notes of @brennanmceachran (12 December 2026), following @jwiedeman
and @parton69, at https://lefttosolve.com/p/oeis-a390380/agent.txt.
The large-modulus bound and its combination with the small-modulus test
give the second line of the two-sided window theorem.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace SignedSquares

/-- Every square in the signed representation is bounded by the input. -/
def Represented (n : ℤ) : Prop :=
  ∃ x y z : ℤ, x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n ∧ n = x ^ 2 + y ^ 2 - z ^ 2

/-- The parameter s is the nonnegative integer part of the square root. -/
structure Exception (n s : ℤ) : Prop where
  nonneg : 0 ≤ s
  lower : s ^ 2 ≤ n
  upper : n ≤ s ^ 2 + 2 * s
  missing : ¬ Represented n

variable {n s Q p q : ℤ}

private lemma square_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx
  · have : x ^ 2 = 4 * (x / 2) ^ 2 := by
      conv => lhs; rw [show x = 2 * (x / 2) by omega]
      ring
    omega
  · have : x ^ 2 = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by
      conv => lhs; rw [show x = 1 + 2 * (x / 2) by omega]
      ring
    omega

/-- Translating a root by a multiple of the modulus preserves its square. -/
private lemma move_root {x y : ℤ} (hx : Q ∣ n - x ^ 2) (hy : Q ∣ y - x) :
    Q ∣ n - y ^ 2 := by
  rw [show n - y ^ 2 = (n - x ^ 2) - (y - x) * (y + x) by ring]
  exact dvd_sub hx (dvd_mul_of_dvd_left hy _)

/-- The ordinary signed-square factorization, allowing Q on either side of s. -/
private lemma factor_contradiction (e : Exception n s) {y c : ℤ}
    (hQ : 0 < Q) (hy : 0 ≤ y) (hys : y ≤ s)
    (hsize : (s + 1 - Q) ^ 2 ≤ y ^ 2) (hf : n - y ^ 2 = Q * c)
    (hpar : (Q + c) % 2 = 0) : False := by
  have hyy : y ^ 2 ≤ n := by nlinarith [e.lower]
  have hc : 0 ≤ c := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hQ h
    omega
  have hsum : Q + c ≤ 2 * s := by
    by_contra! h
    have h' : 2 * s + 2 ≤ Q + c := by omega
    nlinarith [e.upper, mul_le_mul_of_nonneg_left h' hQ.le]
  let x := (Q + c) / 2
  have hx : 2 * x = Q + c := by dsimp [x]; omega
  apply e.missing
  refine ⟨x, y, x - Q, ?_, hyy, ?_, ?_⟩
  · nlinarith [e.lower, show 0 ≤ x by omega, show x ≤ s by omega]
  · nlinarith [e.lower, show -s ≤ x - Q by omega, show x - Q ≤ s by omega]
  · nlinarith [congrArg (fun z => z * Q) hx]

theorem Exception.remainder (e : Exception n s) : (n - s ^ 2) % 4 = 2 := by
  have hpos : 0 < s := by
    by_contra! h
    have hs : s = 0 := by linarith [e.nonneg]
    have hn : n = 0 := by nlinarith [e.upper, e.lower]
    exact e.missing ⟨0, 0, 0, by simp [hn], by simp [hn], by simp [hn], by simp [hn]⟩
  by_cases ho : (n - s ^ 2) % 2 = 1
  · exact (factor_contradiction e (Q := 1) (c := n - s ^ 2) (by decide) hpos.le le_rfl
      (by simp) (by ring) (by omega)).elim
  by_contra h
  exact factor_contradiction e (Q := 2) (c := (n - s ^ 2) / 2) (by decide) hpos.le le_rfl
    (by nlinarith) (by omega) (by omega)

/-- For Q ≤ s every root has an even displacement from s modulo Q. -/
theorem Exception.even_displacement (e : Exception n s) {u : ℤ}
    (hQ : 0 < Q) (hQs : Q ≤ s) (ho : Q % 2 = 1) (hu : Q ∣ n - u ^ 2) :
    ((s - u) % Q) % 2 = 0 := by
  let j := (s - u) % Q
  have hj : 0 ≤ j := Int.emod_nonneg _ hQ.ne'
  have hjQ : j < Q := Int.emod_lt_of_pos _ hQ
  have hd : Q ∣ n - (s - j) ^ 2 := by
    apply move_root hu
    exact ⟨(s - u) / Q, by unfold j; linarith [Int.emod_add_mul_ediv (s - u) Q]⟩
  obtain ⟨c, hc⟩ := hd
  change j % 2 = 0
  by_contra h
  apply factor_contradiction e hQ (by omega : 0 ≤ s - j) (by omega) _ hc
  · have hp := congrArg (· % 2) hc
    simp only [Int.mul_emod Q c, ho, one_mul, Int.emod_emod] at hp
    have := e.remainder
    have := square_mod_four s
    have := square_mod_four (s - j)
    omega
  · nlinarith

/-- If s < Q < 2s, both signs of a centered root must miss [Q-s,s]. -/
theorem Exception.large_root (e : Exception n s) {u : ℤ}
    (hsQ : s < Q) (ho : Q % 2 = 1) (hu : Q ∣ n - u ^ 2)
    (hl : -Q < 2 * u) (hh : 2 * u < Q) : s - Q < u ∧ u < Q - s := by
  have hQ : 0 < Q := by linarith [e.nonneg]
  have forbid : ∀ y : ℤ, Q - s ≤ y → y ≤ s → Q ∣ n - y ^ 2 → (n - y) % 2 = 1 → False := by
    intro y hy hys hd hpar
    obtain ⟨c, hc⟩ := hd
    apply factor_contradiction e hQ (by omega : 0 ≤ y) hys _ hc
    · have hp := congrArg (· % 2) hc
      simp only [Int.mul_emod Q c, ho, one_mul, Int.emod_emod] at hp
      have := square_mod_four y
      omega
    · nlinarith
  have positive : ∀ v : ℤ, Q - s ≤ v → 2 * v < Q → Q ∣ n - v ^ 2 → False := by
    intro v hv hv' hd
    by_cases hpar : (n - v) % 2 = 1
    · exact forbid v hv (by omega) hd hpar
    · have hd' : Q ∣ n - (-v) ^ 2 := by simpa only [neg_sq] using hd
      exact forbid (Q - v) (by omega) (by omega) (move_root hd' ⟨1, by ring⟩) (by omega)
  exact ⟨by_contra fun h => positive (-u) (by omega) (by omega) (by simpa using hu),
    by_contra fun h => positive u (by omega) hh hu⟩

/-- A subtraction of even length cannot wrap past an odd modulus
when both remainders are even. -/
private lemma no_wrap {u v : ℤ} (hQ : 0 < Q) (ho : Q % 2 = 1)
    (hl : 0 ≤ v) (hh : v < Q) (hv : v % 2 = 0)
    (h₁ : u % Q % 2 = 0) (h₂ : (u - v) % Q % 2 = 0) :
    (u - v) % Q = u % Q - v := by
  have hlo := Int.emod_nonneg u hQ.ne'
  have hhi := Int.emod_lt_of_pos u hQ
  rw [← Int.emod_sub_emod] at h₂ ⊢
  by_cases h : u % Q < v
  · rw [← Int.add_mul_emod_self_left (u % Q - v) Q 1, mul_one,
      Int.emod_eq_of_lt (a := u % Q - v + Q) (b := Q) (by omega) (by omega)] at h₂
    omega
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Equation (1) for two CRT components, one of which may vanish. -/
theorem Exception.signed_bound (e : Exception n s) {x y : ℤ}
    (hQ : 0 < Q) (hQs : Q ≤ s) (ho : Q % 2 = 1)
    (hx : 0 ≤ x) (hxQ : 2 * x < Q) (hy : 0 ≤ y) (hyQ : 2 * y < Q)
    (h₁ : Q ∣ n - (y + x) ^ 2) (h₂ : Q ∣ n - (y - x) ^ 2) :
    x + y ≤ s % Q ∧ s % Q + (x + y) < Q := by
  have start : (s + (y + x)) % Q % 2 = 0 := by
    simpa only [sub_neg_eq_add] using
      e.even_displacement hQ hQs ho (u := -(y + x)) (by simpa only [neg_sq] using h₁)
  have mid : (s + (y + x) - 2 * x) % Q % 2 = 0 := by
    rw [show s + (y + x) - 2 * x = s - (-(y - x)) by ring]
    exact e.even_displacement hQ hQs ho (by simpa only [neg_sq] using h₂)
  have last : (s + (y + x) - 2 * x - 2 * y) % Q % 2 = 0 := by
    rw [show s + (y + x) - 2 * x - 2 * y = s - (y + x) by ring]
    exact e.even_displacement hQ hQs ho h₁
  have step₁ := no_wrap hQ ho (by omega) hxQ (by omega) start mid
  have step₂ := no_wrap hQ ho (by omega) hyQ (by omega) mid last
  have remain := Int.emod_nonneg (s + (y + x) - 2 * x - 2 * y) hQ.ne'
  rw [step₂, step₁, ← Int.emod_add_emod] at remain
  have hlo := Int.emod_nonneg s hQ.ne'
  have hhi := Int.emod_lt_of_pos s hQ
  by_cases h : s % Q + (y + x) < Q
  · rw [Int.emod_eq_of_lt (by omega) h] at remain
    omega
  rw [← Int.sub_mul_emod_self_left (s % Q + (y + x)) Q 1, mul_one,
    Int.emod_eq_of_lt (a := s % Q + (y + x) - Q) (b := Q) (by omega) (by omega)] at remain
  omega

/-- Pick the representative in the open centered interval of an odd modulus. -/
private lemma center (hQ : 0 < Q) (ho : Q % 2 = 1) (x : ℤ) :
    ∃ z : ℤ, -Q < 2 * z ∧ 2 * z < Q ∧ Q ∣ z - x := by
  have hlo := Int.emod_nonneg x hQ.ne'
  have hhi := Int.emod_lt_of_pos x hQ
  have h := Int.emod_add_mul_ediv x Q
  by_cases hx : 2 * (x % Q) < Q
  · exact ⟨x % Q, by omega, hx, -(x / Q), by linarith⟩
  exact ⟨x % Q - Q, by omega, by omega, -(x / Q) - 1, by linarith⟩

/-- Take a multiple of p which is a root modulo q. The coefficient
is a centered absolute value modulo q. -/
private lemma second_component (hc : IsCoprime p q) (hq : 0 < q) (hoq : q % 2 = 1)
    (hb : ∃ b : ℤ, q ∣ n - b ^ 2) :
    ∃ v : ℤ, 0 ≤ v ∧ 2 * v < q ∧ q ∣ n - (p * v) ^ 2 := by
  obtain ⟨a, d, had⟩ := hc
  obtain ⟨b, hb⟩ := hb
  obtain ⟨v, hl, hh, k, hk⟩ := center hq hoq (a * b)
  have hv : q ∣ n - (p * v) ^ 2 := by
    apply move_root hb
    refine ⟨p * k - d * b, ?_⟩
    linear_combination p * hk + b * had
  by_cases h : 0 ≤ v
  · exact ⟨v, h, hh, hv⟩
  exact ⟨-v, by omega, by omega, by simpa only [mul_neg, neg_sq] using hv⟩

/-- A centered root modulo q can be lifted into the centered interval
modulo p*q only with an index in [-t,t], where t = (p*q-s)/q. -/
private lemma index_bound {z i t r : ℤ} (hq : 0 < q)
    (hlo : r - q ≤ z) (hhi : z ≤ q - r)
    (hl : -(q * t + r) < z + q * i) (hh : z + q * i < q * t + r) :
    -t ≤ i ∧ i ≤ t := by
  constructor
  · by_contra! h
    have hi : i ≤ -t - 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left hi hq.le]
  · by_contra! h
    have hi : t + 1 ≤ i := by omega
    nlinarith [mul_le_mul_of_nonneg_left hi hq.le]

private lemma residue_sum (hq : 0 < q) (p s : ℤ) :
    s % q + (p * q - s) % q ≤ q := by
  have h₁ := Int.emod_lt_of_pos s hq
  have h₂ := Int.emod_lt_of_pos (p * q - s) hq
  have h : (s % q + (p * q - s) % q) % q = 0 := by
    rw [Int.emod_add_emod, Int.add_emod_emod, show s + (p * q - s) = p * q by ring]
    simp
  by_contra! hh
  rw [← Int.sub_mul_emod_self_left (s % q + (p * q - s) % q) q 1, mul_one,
    Int.emod_eq_of_lt (a := s % q + (p * q - s) % q - q) (b := q)
      (by omega) (by omega)] at h
  omega

/-- The two lifts with opposite p-signs have indices in the same short
interval. Keeping the floor here removes an entire half-step. -/
private lemma upper_budget (e : Exception n s) {y u : ℤ} (hp : 0 < p)
    (hq : 0 < q) (hqs : q ≤ s) (hoq : q % 2 = 1)
    (hsQ : s < p * q) (hoQ : (p * q) % 2 = 1)
    (hy : q ∣ n - y ^ 2)
    (h₁ : p * q ∣ n - (y + q * u) ^ 2)
    (h₂ : p * q ∣ n - (y - q * u) ^ 2) :
    min (2 * u) (p - 2 * u) ≤ 2 * ((p * q - s) / q) := by
  let t := (p * q - s) / q
  let r := (p * q - s) % q
  have ht : q * t + r = p * q - s := by
    unfold t r
    linarith [Int.emod_add_mul_ediv (p * q - s) q]
  obtain ⟨z, hzl, hzh, hd⟩ := center hq hoq y
  have hz := move_root hy hd
  have bound : r - q ≤ z ∧ z ≤ q - r := by
    have small : ∀ v : ℤ, 0 ≤ v → 2 * v < q → q ∣ n - v ^ 2 → v ≤ s % q := by
      intro v hv hqv hvn
      have h := e.signed_bound hq hqs hoq hv hqv (by decide : (0 : ℤ) ≤ 0)
        (by omega) (by simpa using hvn) (by simpa using hvn)
      simpa using h.1
    have hr : s % q + r ≤ q := residue_sum hq p s
    by_cases h : 0 ≤ z
    · have := small z h hzh hz
      omega
    · have := small (-z) (by omega) (by omega) (by simpa only [neg_sq] using hz)
      omega
  obtain ⟨j, hj⟩ := hd
  have lift : ∀ x : ℤ, p * q ∣ n - (y + q * x) ^ 2 →
      ∃ k : ℤ, -t ≤ x - j + p * k ∧ x - j + p * k ≤ t := by
    intro x hx
    obtain ⟨w, hwl, hwh, hw⟩ := center (mul_pos hp hq) hoQ (y + q * x)
    have hw' := e.large_root hsQ hoQ (move_root hx hw) hwl hwh
    obtain ⟨k, hk⟩ := hw
    have hwz : w = z + q * (x - j + p * k) := by
      linear_combination hk - hj
    refine ⟨k, index_bound hq bound.1 bound.2 ?_ ?_⟩ <;> rw [← hwz, ht] <;> omega
  obtain ⟨k, hk⟩ := lift u h₁
  obtain ⟨l, hl⟩ := lift (-u) (by simpa only [mul_neg, ← sub_eq_add_neg] using h₂)
  have hdiff : -(2 * t) ≤ 2 * u + p * (k - l) ∧ 2 * u + p * (k - l) ≤ 2 * t := by
    rw [mul_sub]
    omega
  change min (2 * u) (p - 2 * u) ≤ 2 * t
  by_cases h : 0 ≤ k - l
  · have := mul_nonneg hp.le h
    omega
  have := mul_le_mul_of_nonneg_left (show k - l ≤ -1 by omega) hp.le
  omega

/-- Equation (2). For a centered p-component u, the two alternatives
bound its size on opposite sides of s. Integer division is Euclidean.
The second conclusion is doubled to avoid fractions. -/
theorem Exception.two_sided_window (e : Exception n s) {u : ℤ}
    (hp : 3 ≤ p) (hq : 0 < q) (hop : p % 2 = 1) (hoq : q % 2 = 1)
    (hc : IsCoprime p q) (hu : 0 < u) (hu' : 2 * u < p)
    (ha : p ∣ n - (q * u) ^ 2) (hb : ∃ b : ℤ, q ∣ n - b ^ 2) :
    (s < 2 * (p * q) → p * q ≤ s → u ≤ s / q - p) ∧
    (s < p * q → p * q < 2 * s →
      min (2 * u) (p - 2 * u) ≤ 2 * ((p * q - s) / q)) := by
  have hp' : 0 < p := by omega
  have hQ := mul_pos hp' hq
  have hoQ : (p * q) % 2 = 1 := by rw [Int.mul_emod, hop, hoq]; decide
  obtain ⟨v, hv, hv', hroot⟩ := second_component hc hq hoq hb
  have h₁ : p * q ∣ n - (p * v + q * u) ^ 2 :=
    hc.mul_dvd (move_root ha ⟨v, by ring⟩) (move_root hroot ⟨u, by ring⟩)
  have h₂ : p * q ∣ n - (p * v - q * u) ^ 2 := by
    have ha' : p ∣ n - (-(q * u)) ^ 2 := by simpa only [neg_sq] using ha
    exact hc.mul_dvd (move_root ha' ⟨v, by ring⟩) (move_root hroot ⟨-u, by ring⟩)
  constructor
  · intro hs₂ hs
    have hux : 2 * (q * u) < p * q := by
      nlinarith [mul_lt_mul_of_pos_left hu' hq]
    have hvx : 2 * (p * v) < p * q := by
      nlinarith [mul_lt_mul_of_pos_left hv' hp']
    have h := (e.signed_bound hQ hs hoQ (mul_pos hq hu).le hux
      (mul_nonneg hp'.le hv) hvx h₁ h₂).1
    rw [← Int.sub_mul_emod_self_left s (p * q) 1, mul_one,
      Int.emod_eq_of_lt (by omega) (by omega)] at h
    suffices u + p ≤ s / q by omega
    apply (Int.le_ediv_iff_mul_le hq).mpr
    nlinarith [mul_nonneg hp'.le hv]
  · intro hs hs₂
    have hqs : q ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hp hq.le]
    exact upper_budget e hp' hq hqs hoq hs hoQ hroot h₁ h₂

/-- Equation (3) in positive form. If p and q are coprime odd moduli,
n is a nonzero square modulo p and has a root modulo q, and
s/(p+1) < q < s/(p-1), then a bounded representation exists. -/
theorem represented_of_open_window (hs : 0 ≤ s) (lo : s ^ 2 ≤ n)
    (hi : n ≤ s ^ 2 + 2 * s) (hp : 3 ≤ p) (hq : 0 < q)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hc : IsCoprime p q)
    (hn : ¬ p ∣ n) (ha : ∃ a : ℤ, p ∣ n - a ^ 2) (hb : ∃ b : ℤ, q ∣ n - b ^ 2)
    (h₁ : s < (p + 1) * q) (h₂ : (p - 1) * q < s) : Represented n := by
  by_contra hex
  have e : Exception n s := ⟨hs, lo, hi, hex⟩
  obtain ⟨u, hu, hu', hroot⟩ := second_component hc.symm (by omega) hop ha
  have hup : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega] at hroot
    exact hn (by simpa using hroot)
  obtain ⟨small, large⟩ := e.two_sided_window hp hq hop hoq hc hup hu' hroot hb
  have hpq := mul_le_mul_of_nonneg_right hp hq.le
  by_cases h : p * q ≤ s
  · have hh := small (by nlinarith) h
    have : s / q < p + 1 := by
      by_contra! hn'
      exact h₁.not_ge ((Int.le_ediv_iff_mul_le hq).mp hn')
    omega
  have hh := large (by omega) (by nlinarith)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by nlinarith)] at hh
  omega

/-- The inclusive cutoffs used by the two histograms in Section 7.
The interval endpoints S and U can be shared by all candidates in
S ≤ s < U. In the second branch (S + q - 1) / q is the ceiling. -/
theorem Exception.histogram_cutoff (e : Exception n s) {u S U : ℤ}
    (hp : 3 ≤ p) (hq : 0 < q) (hop : p % 2 = 1) (hoq : q % 2 = 1)
    (hc : IsCoprime p q) (hu : 0 < u) (hu' : 2 * u < p)
    (ha : p ∣ n - (q * u) ^ 2) (hb : ∃ b : ℤ, q ∣ n - b ^ 2)
    (hS : S ≤ s) (hU : s < U) (lo : U ≤ 2 * (p * q)) (hi : p * q < 2 * S) :
    u ≤ U / q - p ∨ min u ((p + 1) / 2 - u) ≤ p - (S + q - 1) / q := by
  obtain ⟨small, large⟩ := e.two_sided_window hp hq hop hoq hc hu hu' ha hb
  by_cases h : p * q ≤ s
  · left
    have hh := small (by omega) h
    have hdiv : s / q ≤ U / q := by
      apply (Int.le_ediv_iff_mul_le hq).mpr
      exact le_trans ((Int.le_ediv_iff_mul_le hq).mp le_rfl) hU.le
    omega
  right
  have hh := large (by omega) (by omega)
  let d := (p * q - s) / q
  have hmul : d * q ≤ p * q - s := (Int.le_ediv_iff_mul_le hq).mp le_rfl
  have hceil : (S + q - 1) / q ≤ p - d := by
    by_contra! hn
    have hm := (Int.le_ediv_iff_mul_le hq).mp
      (show p - d + 1 ≤ (S + q - 1) / q by omega)
    nlinarith
  change min (2 * u) (p - 2 * u) ≤ 2 * d at hh
  omega

end SignedSquares
