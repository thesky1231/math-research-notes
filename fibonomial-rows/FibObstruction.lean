import FibTransform
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Lucas congruences excluding integral zeros

For each prime divisor of a specially chosen odd norm, diagonalize
the two-row recurrence in its residue field. This produces a Lucas
number divisible by the prime and hence a square root of five.
-/

namespace FibRoot

def w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)

lemma sign_square (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma anti_one (k : ℕ) : w k + 1 = (-1) ^ k * (L k * L (k + 1)) := by
  unfold w
  rw [← lucas_first, mul_add, sign_square]

lemma anti_four (k : ℕ) :
    w k + (-4) = (-1) ^ k * ((3 * F k - F (k + 1)) * L (k + 2)) := by
  unfold w
  rw [← lucas_second]
  linear_combination 4 * sign_square k

lemma w0 : w 0 = 1 := by decide
lemma w1 : w 1 = -4 := by decide

variable {p : ℕ} [Fact p.Prime]

lemma lucas_collision {v : ℤ} (hv : v = 1 ∨ v = -4) (k : ℕ)
    (hc : (w k : ZMod p) + v = 0) : ∃ j : ℕ, (L j : ZMod p) = 0 := by
  have hu : (((-1 : ℤ) ^ k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← Int.cast_add] at hc
  rcases hv with rfl | rfl
  · rw [anti_one, Int.cast_mul, Int.cast_mul] at hc
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
    · exact ⟨k, h⟩
    exact ⟨k + 1, h⟩
  rw [anti_four, Int.cast_mul, Int.cast_mul] at hc
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
  · cases k with
    | zero => simp [F] at h
    | succ j =>
      rw [prev_lucas] at h
      exact ⟨j, h⟩
  exact ⟨k + 2, h⟩

lemma two_nonzero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  simpa using ZMod.prime_ne_zero p 2 hp

lemma at_five (k : ℕ) : (L k : ZMod 5) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hn := congrArg (Int.castRingHom (ZMod 5)) (lucas_norm k)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
    Int.coe_castRingHom] at hn
  rw [h, show (5 : ZMod 5) = 0 by decide] at hn
  have hu : (4 : ZMod 5) * (-1) ^ k ≠ 0 :=
    mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  exact hu (by simpa using hn.symm)

/-- The product of signed terms can have a collision only at primes
where five is a nonzero square, provided minus one is a square. -/
lemma good_prime (hp : p ≠ 2) {r : ZMod p} (hr : r ^ 2 = -1)
    (hL : ∃ j : ℕ, (L j : ZMod p) = 0) : (p : ZMod 5) ^ 2 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨j, hj⟩ := hL
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact at_five j hj
  have hn : (L j : ZMod p) ^ 2 - 5 * (F j : ZMod p) ^ 2 = 4 * (-1) ^ j := by
    have eq := congrArg (Int.castRingHom (ZMod p)) (lucas_norm j)
    simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Int.coe_castRingHom] using eq
  rw [hj] at hn
  have hx : (2 * r ^ (j + 1)) ^ 2 = 5 * (F j : ZMod p) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (j+1) 2, pow_mul, hr, pow_succ]
    linear_combination hn
  have hr' : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hf : (F j : ZMod p) ≠ 0 := by
    intro h
    have hh : (2 * r ^ (j + 1)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (two_nonzero hp) (pow_ne_zero _ hr'))
    exact hh (by rw [hx, h]; ring)
  have h5 : IsSquare ((5 : ℕ) : ZMod p) := by
    refine ⟨(2 * r ^ (j + 1)) / F j, ?_⟩
    rw [← sq, div_pow, hx]
    push_cast
    field_simp
  have hs : IsSquare (p : ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp).mpr h5
  have hnz := ZMod.prime_ne_zero 5 p hp5.symm
  obtain ⟨x, hx'⟩ := hs
  rw [hx'] at hnz ⊢
  exact (show ∀ v : ZMod 5, v * v ≠ 0 → (v * v) ^ 2 = 1 by decide) x hnz


noncomputable def value (m : ℕ) (a : ℤ) : ℤ := (Q m).eval a

lemma value_step (m : ℕ) (a : ℤ) :
    (value (m + 1) a : ZMod p) = (L (2*m+1) : ZMod p) * value m a +
      (-1 : ZMod p)^m * a * value m (-a) := by
  have h := congrArg (Int.castRingHom (ZMod p)) (Q_step m a)
  simpa only [value, map_mul, map_add, map_pow, map_neg, map_one, Int.coe_castRingHom] using h

lemma value_nonzero_five (m : ℕ) {a : ℤ} (ha : (a : ZMod 5) = 0) :
    (value m a : ZMod 5) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction m with
  | zero => simp [value, Q_zero]
  | succ m ih =>
    rw [value_step, ha, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (at_five _) ih

noncomputable def project (m : ℕ) (a : ℤ) (r : ZMod p) : ZMod p :=
  (value m a : ZMod p) + r * value m (-a)

lemma project_step (m : ℕ) (a : ℤ) {r : ZMod p} (hr : r ^ 2 = -1) :
    project (m + 1) a r =
      ((L (2*m+1) : ZMod p) - (-1 : ZMod p)^m * a * r) * project m a r := by
  unfold project
  rw [value_step, value_step, neg_neg, Int.cast_neg]
  linear_combination (-1 : ZMod p)^m * a * value m (-a) * hr

lemma factor_vanish (m : ℕ) (a : ℤ) (r : ZMod p) :
    (L (2*m+1) : ZMod p) - (-1 : ZMod p)^m * a * r = 0 ↔
      (w m : ZMod p) = a * r := by
  have h : (-1 : ZMod p)^m * (-1 : ZMod p)^m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  unfold w
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  constructor
  · intro hz
    rw [sub_eq_zero.mp hz]
    linear_combination (a : ZMod p) * r * h
  intro hz
  linear_combination (-1 : ZMod p)^m * hz - (L (2*m+1) : ZMod p) * h

lemma project_zero (hp : p ≠ 2) (m : ℕ) (a : ℤ) {r : ZMod p} (hr : r ^ 2 = -1) :
    project m a r = 0 ↔ ∃ k < m, (w k : ZMod p) = (a : ZMod p) * r := by
  induction m with
  | zero =>
    have h : (1 : ZMod p) + r ≠ 0 := by
      intro h
      have he : r = -1 := by simpa using eq_neg_of_add_eq_zero_right h
      rw [he, neg_sq, one_pow] at hr
      apply two_nonzero hp
      linear_combination hr
    simp [project, value, Q_zero, h]
  | succ m ih =>
    rw [project_step m a hr, mul_eq_zero, factor_vanish, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨m, by omega, h⟩
      exact ⟨k, by omega, h⟩
    rintro ⟨k, hk, h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
    · exact Or.inr ⟨k,h',h⟩
    exact Or.inl (h' ▸ h)

lemma prime_restriction {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : value m a = 0)
    {v : ℤ} (hv : v = 1 ∨ v = -4) (hp : p ≠ 2)
    (hd : (a : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0) :
    (p : ZMod 5) ^ 2 = 1 := by
  have hvp : (v : ZMod p) ≠ 0 := by
    rcases hv with rfl | rfl
    · simp
    rw [Int.cast_neg, Int.cast_ofNat]
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (two_nonzero hp))
  have hpa : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hd
    exact pow_ne_zero 2 hvp hd
  let r := (v : ZMod p) / a
  have hr : r ^ 2 = -1 := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hpa)]
    linear_combination hd
  have hv' : (a : ZMod p) * r = v := by unfold r; field_simp
  have h₁ : project m a r = 0 := by
    apply (project_zero hp m a hr).mpr
    rw [hv']
    rcases hv with rfl | rfl
    · exact ⟨0, by omega, by rw [w0]⟩
    exact ⟨1, by omega, by rw [w1]⟩
  have h₂ : project m a (-r) = 0 := by
    unfold project at h₁ ⊢
    rw [ha, Int.cast_zero, zero_add] at h₁
    rw [ha, Int.cast_zero, zero_add, neg_mul, h₁, neg_zero]
  obtain ⟨k, _, hk⟩ := (project_zero hp m a (by rw [neg_sq, hr] : (-r)^2 = -1)).mp h₂
  rw [mul_neg, hv'] at hk
  exact good_prime hp hr (lucas_collision hv k (by rw [hk, neg_add_cancel]))


lemma from_prime_factors (N : ℕ) (hN : 0 < N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → (p : ZMod 5) ^ 2 = 1) :
    (N : ZMod 5) ^ 2 = 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases he : N = 1
    · simp [he]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hN)
    have hl : k < p * k := by nlinarith [hp.two_le]
    rw [Nat.cast_mul, mul_pow, h p hp (dvd_mul_right _ _), one_mul]
    exact ih k hl hk (fun l hl hld => h l hl (dvd_mul_of_dvd_right hld _))

lemma odd_norm {a v : ℤ} {m : ℕ} (hm : 2 ≤ m) (ha : value m a = 0)
    (hv : v = 1 ∨ v = -4) (ho : (a : ZMod 2) ^ 2 + (v : ZMod 2) ^ 2 ≠ 0) :
    ((a : ZMod 5) ^ 2 + (v : ZMod 5) ^ 2) ^ 2 = 1 := by
  let N := (a ^ 2 + v ^ 2).toNat
  have hpos : 0 < a ^ 2 + v ^ 2 := by
    rcases hv with rfl | rfl <;> nlinarith [sq_nonneg a]
  have hN : (N : ℤ) = a ^ 2 + v ^ 2 := Int.toNat_of_nonneg hpos.le
  have hcast (r : ℕ) : (N : ZMod r) = (a : ZMod r) ^ 2 + (v : ZMod r) ^ 2 := by
    rw [← Int.cast_natCast, hN, Int.cast_add, Int.cast_pow, Int.cast_pow]
  rw [← hcast]
  apply from_prime_factors N (by omega)
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    rw [← hcast, ZMod.natCast_eq_zero_iff]
    exact hd
  have hne : p ≠ 2 := by
    rintro rfl
    exact ho hz
  exact prime_restriction hm ha hv hne hz

/-- No even positive Fibonomial row of degree at least four has an
integer zero in its reciprocal Dickson polynomial. -/
theorem no_integer_root (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    (Q m).eval a ≠ 0 := by
  intro h
  change value m a = 0 at h
  have h5 : (a : ZMod 5) ≠ 0 := by
    intro he
    apply value_nonzero_five m he
    rw [h]
    simp
  have forbidden : ((a : ZMod 5) ^ 2 + 1) ^ 2 ≠ 1 :=
    (show ∀ x : ZMod 5, x ≠ 0 → (x ^ 2 + 1) ^ 2 ≠ 1 by decide) _ h5
  apply forbidden
  by_cases he : (a : ZMod 2) = 0
  · have ho : (a : ZMod 2) ^ 2 + ((1 : ℤ) : ZMod 2) ^ 2 ≠ 0 := by rw [he]; decide
    simpa using odd_norm hm h (Or.inl rfl) ho
  have he' : (a : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ he
  have ho : (a : ZMod 2) ^ 2 + ((-4 : ℤ) : ZMod 2) ^ 2 ≠ 0 := by rw [he']; decide
  have hnorm := odd_norm hm h (Or.inr rfl) ho
  rw [show ((-4 : ℤ) : ZMod 5) = 1 by decide, one_pow] at hnorm
  exact hnorm

end FibRoot
