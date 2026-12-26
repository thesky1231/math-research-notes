import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Base identities for the positive Fibonomial rows of OEIS A010048.
The definition is that of @sntntHb in the Left to Solve statement.
The factorial argument and Pascal identity below are adapted from
@follperson's reduction, crediting @LK46DPA and @BulletproofXXII.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.lean
-/

namespace FibRoot

open Finset

def fibonomial (n k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range k, Nat.fib (n - i)) / ∏ i ∈ Finset.range k, Nat.fib (i + 1)

lemma fibonomial_symm (n k : ℕ) (h : k≤n) : fibonomial n k=fibonomial n (n-k) := by
  let ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

  have ff_pos (n : ℕ) : 0 < ff n :=
    Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

  have ff_split (n k : ℕ) (h : k ≤ n) :
      ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    unfold ff
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega

  have fibonomial_quot (n k : ℕ) (h : k ≤ n) :
      fibonomial n k = ff n / (ff (n - k) * ff k) := by
    unfold fibonomial
    rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]

  rw [fibonomial_quot n k h, fibonomial_quot n (n-k) (by omega), Nat.sub_sub_self h, Nat.mul_comm]

set_option maxHeartbeats 1000000 in
theorem identities :
    (∀ n : ℕ, fibonomial n 0=1) ∧ (∀ n : ℕ, fibonomial n n=1) ∧
    ∀ n k : ℕ, k<n → fibonomial (n+1) (k+1) =
      Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
  let ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

  have ff_pos (n : ℕ) : 0 < ff n :=
    Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

  have ff_split (n k : ℕ) (h : k ≤ n) :
      ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    unfold ff
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega

  have fibonomial_quot (n k : ℕ) (h : k ≤ n) :
      fibonomial n k = ff n / (ff (n - k) * ff k) := by
    unfold fibonomial
    rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]


  have ff_succ (n : ℕ) : ff (n+1)=ff n*Nat.fib (n+1) := by
    simp [ff, prod_range_succ]

  have zero (n : ℕ) : fibonomial n 0=1 := by simp [fibonomial]

  have diag (n : ℕ) : fibonomial n n=1 := by
    rw [fibonomial_quot n n le_rfl, Nat.sub_self]
    rw [show ff 0 = 1 by simp [ff], one_mul, Nat.div_self (ff_pos n)]

  have scaled_step (n k : ℕ) (hk : k<n)
      (h1 : ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)=ff n)
      (h0 : ff (n-k)*ff k*fibonomial n k=ff n) :
      (ff (n-k)*ff (k+1)) *
        (Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k)=ff (n+1) := by
    have he : ff (n-k)=ff (n-(k+1))*Nat.fib (n-k) := by
      rw [show n-k=n-(k+1)+1 by omega, ff_succ]
    have hs1 : ff (n-k)*ff (k+1)*fibonomial n (k+1)=ff n*Nat.fib (n-k) := by
      calc
        _ = Nat.fib (n-k)*(ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)) := by rw [he]; ring
        _ = _ := by rw [h1]; ring
    have hs0 : ff (n-k)*ff (k+1)*fibonomial n k=Nat.fib (k+1)*ff n := by
      calc
        _ = Nat.fib (k+1)*(ff (n-k)*ff k*fibonomial n k) := by rw [ff_succ]; ring
        _ = _ := by rw [h0]
    have hf := Nat.fib_add k (n-k)
    rw [show k+(n-k)+1=n+1 by omega] at hf
    calc
      _ = Nat.fib k*(ff (n-k)*ff (k+1)*fibonomial n (k+1)) +
          Nat.fib (n-k+1)*(ff (n-k)*ff (k+1)*fibonomial n k) := by ring
      _ = ff n*(Nat.fib k*Nat.fib (n-k)+Nat.fib (k+1)*Nat.fib (n-k+1)) := by rw [hs1, hs0]; ring
      _ = ff (n+1) := by rw [← hf, ff_succ]

  have scaled (n : ℕ) : ∀ k≤n, ff (n-k)*ff k*fibonomial n k=ff n := by
    induction n with
    | zero =>
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      norm_num [ff, fibonomial]
    | succ n ih =>
      intro j hj
      by_cases hzero : j=0
      · subst j; simp [zero, ff]
      by_cases hdiag : j=n+1
      · subst j; simp [diag, ff]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hk : k<n := by omega
      have hs := scaled_step n k hk (ih (k+1) (by omega)) (ih k (by omega))
      have he : fibonomial (n+1) (k+1) =
          Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
        rw [fibonomial_quot (n+1) (k+1) (by omega), show n+1-(k+1)=n-k by omega, ← hs]
        exact Nat.mul_div_cancel_left _ (mul_pos (ff_pos _) (ff_pos _))
      rw [he, show n+1-(k+1)=n-k by omega]
      exact hs

  have pascal (n k : ℕ) (hk : k<n) :
      fibonomial (n+1) (k+1) = Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
    have hnew := scaled (n+1) (k+1) (by omega)
    rw [show n+1-(k+1)=n-k by omega] at hnew
    have hold := scaled_step n k hk (scaled n (k+1) (by omega)) (scaled n k (by omega))
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (ff_pos _) (ff_pos _)) (hnew.trans hold.symm)

  exact ⟨zero, diag, pascal⟩

theorem zero (n : ℕ) : fibonomial n 0=1 := identities.1 n

theorem diag (n : ℕ) : fibonomial n n=1 := identities.2.1 n

theorem pascal (n k : ℕ) (hk : k<n) :
    fibonomial (n+1) (k+1)=Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k :=
  identities.2.2 n k hk

lemma sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ range (2*m+1), f k = f m +
      ∑ i ∈ range m, (f (m+i+1)+f (m-(i+1))) := by
  have hl : ∑ k ∈ range m, f k = ∑ i ∈ range m, f (m-(i+1)) := by
    rw [← sum_range_reflect f m]
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [show 2*m+1=(m+1)+m by omega, sum_range_add, sum_range_succ, hl, sum_add_distrib]
  have hu : (∑ i ∈ range m, f (m+1+i)) = ∑ i ∈ range m, f (m+i+1) := by
    apply sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hu]
  ac_rfl



end FibRoot
