import FibInput
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A two-row relation for the positive Fibonomial coefficients

The signed Lucas numbers used here are (-1)^j L_(2j+1).
Their sums with the first two entries factor into Lucas numbers.
-/

namespace FibRoot

def F (n : ℕ) : ℤ := Nat.fib n

def L (n : ℕ) : ℤ := 2 * F (n + 1) - F n

def row (n k : ℕ) : ℤ := fibonomial n k

lemma nextF (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  simp [F, Nat.fib_add_two]

lemma addF (n k : ℕ) :
    F (n + k + 1) = F n * F k + F (n + 1) * F (k + 1) := by
  simp [F, Nat.fib_add]

lemma addF' (n k : ℕ) :
    F (n + k + 2) = F n * F (k + 1) + F (n + 1) * (F k + F (k + 1)) := by
  rw [show n + k + 2 = n + (k + 1) + 1 by omega, addF, nextF]

lemma cassini (n : ℕ) :
    F (n + 1) ^ 2 - F n * F (n + 1) - F n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [pow_succ (-1 : ℤ), ← ih]
    change F (n + 2) ^ 2 - F (n + 1) * F (n + 2) - F (n + 1) ^ 2 = _
    rw [nextF]
    ring

lemma lucas_norm (n : ℕ) : L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n := by
  unfold L
  rw [← cassini]
  ring

lemma lucas_first (k : ℕ) :
    L (2 * k + 1) + (-1) ^ k = L k * L (k + 1) := by
  unfold L
  rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
  ring

lemma lucas_second (k : ℕ) :
    L (2 * k + 1) - 4 * (-1) ^ k = (3 * F k - F (k + 1)) * L (k + 2) := by
  unfold L
  rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 2 + 1 = (k + 1) + 2 by omega, nextF (k+1),
    show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
  ring

lemma prev_lucas (k : ℕ) : 3 * F (k + 1) - F (k + 1 + 1) = L k := by
  unfold L
  rw [show k + 1 + 1 = k + 2 by rfl, nextF]
  ring

lemma outside (n k : ℕ) (h : n < k) : row n k = 0 := by
  have hz : (∏ i ∈ Finset.range k, Nat.fib (n - i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
  simp [row, fibonomial, hz]

lemma row_symm (n k : ℕ) (h : k ≤ n) : row n k = row n (n - k) := by
  unfold row
  rw [fibonomial_symm n k h]

lemma pascalZ (n k : ℕ) (h : k ≤ n) :
    row (n + 1) (k + 1) = F k * row n (k + 1) + F (n - k + 1) * row n k := by
  rcases h.eq_or_lt with h | h
  · subst k
    rw [outside n (n+1) (by omega)]
    simp [row, diag, F]
  unfold row F
  exact_mod_cast pascal n k h

lemma ratio (n k : ℕ) (h : k ≤ n) :
    F (k + 1) * row n (k + 1) = F (n - k) * row n k := by
  rcases h.eq_or_lt with h | h
  · subst k
    rw [outside n (n+1) (by omega), Nat.sub_self]
    simp [F]
  have a := pascalZ n k h.le
  have b := pascalZ n (n - (k + 1)) (by omega)
  rw [show n - (k + 1) + 1 = n - k by omega,
    row_symm (n+1) (n-k) (by omega), show n + 1 - (n - k) = k + 1 by omega,
    row_symm n (n-k) (by omega), Nat.sub_sub_self h.le,
    row_symm n (n-(k+1)) (by omega), Nat.sub_sub_self (by omega : k + 1 ≤ n),
    nextF k] at b
  have hf : F (n - k + 1) = F (n - (k + 1)) + F (n - k) := by
    simpa only [show n - (k+1) + 1 = n - k by omega,
      show n - (k+1) + 2 = n - k + 1 by omega] using nextF (n-(k+1))
  rw [hf] at a
  linarith only [a, b]

lemma raise_right (n k : ℕ) (h : k ≤ n) :
    F (k + 1) * row (n + 1) (k + 1) = F (n + 1) * row n k := by
  have hf := addF k (n-k)
  rw [Nat.add_sub_of_le h] at hf
  rw [pascalZ n k h, hf]
  linear_combination F k * ratio n k h

lemma raise_left (n k : ℕ) (h : k ≤ n) :
    F (n - k + 1) * row (n + 1) k = F (n + 1) * row n k := by
  have a := raise_right n (n-k) (by omega)
  rw [row_symm (n+1) (n-k+1) (by omega), show n+1-(n-k+1) = k by omega,
    row_symm n (n-k) (by omega), Nat.sub_sub_self h] at a
  exact a

def prevRow (n k : ℕ) : ℤ := if k = 0 then 0 else row n (k - 1)

lemma previous_ratio (n k : ℕ) (h : k ≤ n) :
    F (n - k + 1) * prevRow n k = F k * row n k := by
  cases k with
  | zero => simp [F, prevRow]
  | succ k =>
    have hh := ratio n k (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega]
    simpa [prevRow] using hh.symm

lemma local_identity (k t : ℕ) (he : (-1 : ℤ) ^ k = (-1) ^ t) :
    F (k + t + 1) * F (k + t + 2) =
      L (k + t + 1) * F (k + 1) * F (t + 1) +
      (-1) ^ (k + 1) * (F k * F (k + 1) + F t * F (t + 1)) := by
  have ht := cassini t
  rw [← he] at ht
  unfold L
  rw [show k + t + 1 + 1 = k + t + 2 by rfl, addF' k t, addF k t, pow_succ (-1 : ℤ)]
  linear_combination -F k * F (k + 1) * ht - F t * F (t + 1) * cassini k

lemma signs (m k : ℕ) (hk : k ≤ 2 * m) :
    (-1 : ℤ) ^ k = (-1) ^ (2 * m - k) := by
  have hsq (j : ℕ) : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = (-1 : ℤ) ^ k * ((-1) ^ (2 * m - k) * (-1) ^ (2 * m - k)) := by rw [hsq, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, pow_mul]
      norm_num

/-- A second-order Pascal identity. Out-of-range neighbors are zero. -/
lemma two_rows (m k : ℕ) (hk : k ≤ 2 * m) :
    row (2 * m + 2) (k + 1) =
      L (2 * m + 1) * row (2 * m) k +
      (-1) ^ (k + 1) * (row (2 * m) (k + 1) + prevRow (2 * m) k) := by
  let n := 2 * m
  let t := n - k
  have he := local_identity k t (signs m k hk)
  rw [show k + t = n by unfold t n; omega] at he
  have hr := raise_right (n + 1) k (by unfold n; omega)
  have hl := raise_left n k hk
  have h₁ := ratio n k hk
  have h₂ := previous_ratio n k hk
  have hld : F (k + 1) * F (t + 1) ≠ 0 := by
    unfold F
    exact mul_ne_zero (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < k + 1)).ne')
      (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < t + 1)).ne')
  apply mul_left_cancel₀ hld
  change F (k + 1) * F (t + 1) * row (n + 1 + 1) (k + 1) =
    F (k + 1) * F (t + 1) *
      (L (n + 1) * row n k + (-1) ^ (k + 1) * (row n (k + 1) + prevRow n k))
  change F (t + 1) * row (n + 1) k = _ at hl
  change F (k + 1) * row n (k + 1) = F t * row n k at h₁
  change F (t + 1) * prevRow n k = _ at h₂
  rw [show n + 2 = n + 1 + 1 by rfl] at he
  linear_combination F (t + 1) * hr + F (n + 1 + 1) * hl + row n k * he
    - (-1 : ℤ) ^ (k + 1) * F (t + 1) * h₁
    - (-1 : ℤ) ^ (k + 1) * F (k + 1) * h₂

end FibRoot
