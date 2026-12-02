/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Adapted from the upstream statement by retaining its four definitions.
Licensed under Apache 2.0. See ../upstream-license/LICENSE and NOTICE.
-/
import Mathlib

/-! The following definitions are from the Left to Solve formalization of Gordon Hamilton’s OEIS A382518,
Git blob e267548dcc8598405ac8e60173a675e4f13e8873. -/

namespace OMA.S_oeis_a382518

def latticeLength (n : ℕ) : Prop :=
  ∃ x y : ℕ, x ^ 2 + y ^ 2 = n

/-- Squared side lengths of a nondegenerate triangle, using two displacement
vectors from the same vertex. The bin test below uses three distinct lengths. -/
def triangle (a b c : ℕ) : Prop :=
  ∃ x y u v : ℤ, x * v ≠ y * u ∧
    x ^ 2 + y ^ 2 = a ∧ u ^ 2 + v ^ 2 = b ∧
    (x - u) ^ 2 + (y - v) ^ 2 = c

def admissible (bin : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ ¬ ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < n ∧
    bin a = k ∧ bin b = k ∧ triangle a b n

def greedy (bin : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    (latticeLength n → IsLeast {k | admissible bin n k} (bin n)) ∧
    (¬ latticeLength n → bin n = 0)

end OMA.S_oeis_a382518
