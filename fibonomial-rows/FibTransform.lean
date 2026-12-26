import FibArithmetic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# The Lucas recurrence for a reciprocal Fibonomial row

The Dickson polynomial agrees with the lift used by the reductions of
@follperson and the authors of the integral-factor step on Left to Solve.
We establish the recurrence at every integer trace by working in the
quadratic algebra with a universal unit of that trace.
-/

namespace FibRoot

open Finset Polynomial

noncomputable def Q (m : ℕ) : ℤ[X] :=
  C (row (2 * m) m) +
  ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)

section Ring

variable {R : Type*} [CommRing R]

def P (n : ℕ) (x : R) : R :=
  ∑ k ∈ range (n + 1), (row n k : R) * x ^ k

lemma sum_next (n : ℕ) (x : R) :
    (∑ k ∈ range (n+1), (row n (k+1) : R) * x ^ (k+1)) = P n x - 1 := by
  have h := sum_range_succ' (fun k => (row n k : R) * x ^ k) (n+1)
  rw [sum_range_succ _ (n+1), outside n (n+1) (by omega),
    show row n 0 = 1 by simp [row, zero]] at h
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, pow_zero, one_mul] at h
  exact eq_sub_of_add_eq h.symm

lemma sum_prev (n : ℕ) (x : R) :
    (∑ k ∈ range (n+1), (prevRow n k : R) * x ^ (k+1)) = x ^ 2 * (P n x - x ^ n) := by
  have h : P n x - x ^ n = ∑ k ∈ range n, (row n k : R) * x ^ k := by
    unfold P
    rw [sum_range_succ, show row n n = 1 by simp [row, diag]]
    simp
  rw [h, mul_sum, sum_range_succ']
  simp only [prevRow, if_true, Int.cast_zero, zero_mul, add_zero,
    Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro k _
  ring

lemma sum_mid (m : ℕ) (x : R) :
    (∑ k ∈ range (2*m+1), (row (2*m+2) (k+1) : R) * x ^ (k+1)) =
      (L (2*m+1) : R) * x * P (2*m) x +
      (∑ k ∈ range (2*m+1), (row (2*m) (k+1) : R) * (-x) ^ (k+1)) +
      ∑ k ∈ range (2*m+1), (prevRow (2*m) k : R) * (-x) ^ (k+1) := by
  unfold P
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [two_rows m k (by have := mem_range.mp hk; omega)]
  push_cast
  rw [neg_pow]
  ring

theorem P_step (m : ℕ) (x : R) :
    P (2*(m+1)) x = (1+x^2) * P (2*m) (-x) + (L (2*m+1) : R) * x * P (2*m) x := by
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  unfold P
  rw [sum_range_succ _ (2*m+2), sum_range_succ' _ (2*m+1),
    show row (2*m+2) 0 = 1 by simp [row, zero],
    show row (2*m+2) (2*m+2) = 1 by simp [row, diag],
    sum_mid, sum_next, sum_prev]
  have hx : (-x) ^ (2*m) = x ^ (2*m) := by rw [pow_mul, neg_sq, pow_mul]
  rw [hx, neg_sq]
  simp only [Int.cast_one, one_mul, pow_zero, P]
  ring

lemma reconstruct (m : ℕ) (a : ℤ) (x y : R) (hxy : x*y=1) (hs : x+y=(a : R)) :
    P (2*m) x = x^m * (((Q m).eval a : ℤ) : R) := by
  have evalD (j : ℕ) :
      (((dickson 1 (1 : ℤ) j).eval a : ℤ) : R) = x^j + y^j := by
    change Int.castRingHom R ((dickson 1 (1 : ℤ) j).eval a) = _
    rw [← eval_map_apply, map_dickson, map_one]
    change (dickson 1 (1 : R) j).eval (a : R) = _
    rw [← hs]
    exact dickson_one_one_eval_add_inv x y hxy j
  unfold P Q
  rw [sum_pairs]
  simp only [eval_add, eval_finsetSum, eval_mul, eval_C, Int.cast_add, Int.cast_sum,
    Int.cast_mul, evalD, mul_add, mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro i hi
  have hk := mem_range.mp hi
  have hr := row_symm (2*m) (m+i+1) (by omega)
  rw [show 2*m-(m+i+1) = m-(i+1) by omega] at hr
  have hpow : x^m * y^(i+1) = x^(m-(i+1)) := by
    calc
      _ = x^(m-(i+1)) * (x*y)^(i+1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i+1 ≤ m)]
      _ = _ := by rw [hxy, one_pow, mul_one]
  rw [hr, ← hpow, pow_add, pow_add]
  ring

end Ring


lemma Q_zero (a : ℤ) : (Q 0).eval a = 1 := by
  simp [Q, row, zero]

/-- The signed recurrence is valid over the integers for every trace. -/
theorem Q_step (m : ℕ) (a : ℤ) :
    (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
      (-1)^m * a * (Q m).eval (-a) := by
  let K := QuadraticAlgebra ℤ (-1) a
  let x : K := QuadraticAlgebra.omega
  let y : K := (a : K) - x
  have coe (z : ℤ) : algebraMap ℤ K z = (z : K) := by
    simp
  have hx : x*x = -1 + (a : K)*x := by
    rw [show x * x = algebraMap ℤ K (-1) + algebraMap ℤ K a * x by
      exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    rw [coe, coe]
    norm_num
  have hxy : x*y = 1 := by
    unfold y
    rw [mul_sub, hx]
    ring
  have hs : x+y = (a : K) := by unfold y; ring
  have hn : -x + -y = ((-a : ℤ) : K) := by rw [Int.cast_neg, ← hs]; ring
  have h := P_step m x
  rw [reconstruct (m+1) a x y hxy hs,
    reconstruct m (-a) (-x) (-y) (by rw [neg_mul_neg, hxy]) hn,
    reconstruct m a x y hxy hs] at h
  have he : 1+x^2 = (a : K) * x := by rw [sq, hx]; ring
  rw [he, neg_pow] at h
  have eq : x^(m+1) * algebraMap ℤ K ((Q (m+1)).eval a) =
      x^(m+1) * algebraMap ℤ K (L (2*m+1) * (Q m).eval a + (-1)^m * a * (Q m).eval (-a)) := by
    simp only [map_add, map_mul, map_pow, map_neg, map_one]
    simp only [coe]
    rw [h]
    ring
  have hu : y^(m+1) * x^(m+1) = 1 := by rw [← mul_pow, mul_comm, hxy, one_pow]
  have h' := congrArg (fun z => y^(m+1) * z) eq
  rw [← mul_assoc, ← mul_assoc, hu, one_mul, one_mul] at h'
  apply (QuadraticAlgebra.algebraMap_injective (R := ℤ) (a := -1) (b := a))
  exact h'

end FibRoot
