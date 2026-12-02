import Mathlib

/-!
# Three finite-difference bounds for Pierce division data

The dividend `a` is fixed. For orbit states, `x (i+1) = a % x i` and
`q i = a / x i`. All three bounds are proved from their explicit finite
division equations. See the accompanying README for their hypotheses,
proof outlines and references.
-/

namespace PiercePeriodic

/-- The signed forward difference with stride `p`. -/
def diff (p : ℕ) (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => x j
  | k + 1, j => diff p x k j - diff p x k (j + p)

/-- A discrete product rule applied to the division equations and a periodic
gap pattern. -/
theorem difference_equation (x q : ℕ → ℤ) (a H : ℤ) (p N : ℕ)
    (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H) :
    ∀ k j : ℕ, j + (k + 1) * p < N →
      q j * diff p x (k + 1) j + diff p x (k + 1) (j + 1) =
        ((k : ℤ) + 1) * H * diff p x k (j + p) := by
  intro k
  induction k with
  | zero =>
    intro j inside
    have I : j + p < N := by simpa using inside
    have A := rec j (by omega)
    have B := rec (j + p) I
    rw [period j I, show j + p + 1 = j + 1 + p by omega] at B
    simp only [diff, Nat.cast_zero, zero_add, one_mul]
    linear_combination A - B
  | succ k ih =>
    intro j inside
    rw [Nat.succ_mul] at inside
    have A := ih j (by omega)
    have B := ih (j + p) (by omega)
    rw [period j (by omega), show j + p + 1 = j + 1 + p by omega] at B
    simp only [Nat.cast_succ]
    change q j * (diff p x (k + 1) j - diff p x (k + 1) (j + p)) +
      (diff p x (k + 1) (j + 1) - diff p x (k + 1) (j + 1 + p)) =
      ((k : ℤ) + 1 + 1) * H * (diff p x k (j + p) - diff p x k (j + p + p))
    have C : diff p x (k + 1) (j + p) = diff p x k (j + p) - diff p x k (j + p + p) := rfl
    linear_combination A - B + H * C

private theorem absolute_bound (c u v w : ℤ) (hc : 0 ≤ c) :
    |c * u - v + w| ≤ c * |u| + |v| + |w| := by
  calc |c * u - v + w| ≤ |c * u - v| + |w| := abs_add_le ..
       _ ≤ (|c * u| + |-v|) + |w| := by
         rw [sub_eq_add_neg]
         exact add_le_add_left (abs_add_le ..) _
       _ = _ := by simp [abs_mul, abs_of_nonneg hc]

/-- Once the quotient reaches twice the scale of the order times the period
increment, the stride differences shrink by a factor 2 at each order. -/
theorem contraction (x q : ℕ → ℤ) (a H B : ℤ) (p N K J : ℕ)
    (hH : 0 < H) (pos : ∀ j < N, 0 < x j) (upper : ∀ j < N, x j ≤ B)
    (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H)
    (large : ∀ j : ℕ, J ≤ j → j < N → 2 * ((K : ℤ) * H + 2) ≤ q j) :
    ∀ r : ℕ, r ≤ K → ∀ j : ℕ, J ≤ j → j + r * (p + 1) < N →
      (2 : ℤ) ^ r * |diff p x r j| ≤ B := by
  intro r
  induction r with
  | zero =>
    intro _ j _ inside
    have I : j < N := by omega
    simpa [diff, abs_of_pos (pos j I)] using upper j I
  | succ r ih =>
    intro rK j Jj inside
    have W : j + r * (p + 1) + p + 1 < N := by rwa [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc] at inside
    have I₁ := ih (by omega) (j + p) (by omega) (by omega)
    have I₂ := ih (by omega) (j + 1) (by omega) (by omega)
    have I₃ := ih (by omega) (j + 1 + p) (by omega) (by omega)
    have Iq : j + (r + 1) * p < N := by
      have U : (r + 1) * p ≤ (r + 1) * (p + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have E := difference_equation x q a H p N rec period r j Iq
    let c := ((r : ℤ) + 1) * H
    have hc : 0 < c := mul_pos (by positivity) hH
    have scale : 2 * (c + 2) ≤ q j := by
      have t : (r : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast rK
      have m := mul_le_mul_of_nonneg_right t hH.le
      have D := large j Jj (by omega)
      dsimp [c]; linarith
    have qpos : 0 ≤ q j := by omega
    have E' : q j * diff p x (r + 1) j = c * diff p x r (j + p) - diff p x r (j + 1) + diff p x r (j + 1 + p) := by
      change q j * diff p x (r + 1) j + (diff p x r (j + 1) - diff p x r (j + 1 + p)) = _ at E
      dsimp [c]; linarith
    have A : q j * |diff p x (r + 1) j| ≤
        c * |diff p x r (j + p)| + |diff p x r (j + 1)| + |diff p x r (j + 1 + p)| := by
      calc _ = |q j * diff p x (r + 1) j| := by rw [abs_mul, abs_of_nonneg qpos]
           _ = _ := congrArg abs E'
           _ ≤ _ := absolute_bound _ _ _ _ hc.le
    apply le_of_mul_le_mul_left (a := c + 2) _ (by omega)
    calc
      (c + 2) * (2 ^ (r + 1) * |diff p x (r + 1) j|) = 2 ^ r * (2 * (c + 2) * |diff p x (r + 1) j|) := by ring
      _ ≤ 2 ^ r * (q j * |diff p x (r + 1) j|) := by gcongr
      _ ≤ 2 ^ r * (c * |diff p x r (j + p)| + |diff p x r (j + 1)| + |diff p x r (j + 1 + p)|) := by gcongr
      _ = c * (2 ^ r * |diff p x r (j + p)|) + (2 ^ r * |diff p x r (j + 1)|) + (2 ^ r * |diff p x r (j + 1 + p)|) := by ring
      _ ≤ c * B + B + B := add_le_add (add_le_add (mul_le_mul_of_nonneg_left I₁ hc.le) I₂) I₃
      _ = (c + 2) * B := by ring

/-- A row of `k+1` zero stride differences of order `k` forces a zero orbit
state after `k` strides. -/
theorem zero_descent (x q : ℕ → ℤ) (a H : ℤ) (p N : ℕ) (hH : 0 < H)
    (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H) :
    ∀ k j : ℕ, j + k * (p + 1) < N →
      (∀ i ≤ k, diff p x k (j + i) = 0) → x (j + k * p) = 0 := by
  intro k
  induction k with
  | zero =>
    intro j inside Z
    simpa [diff] using Z 0 (by omega)
  | succ k ih =>
    intro j inside Z
    have W : j + (k + 1) * p + k + 1 < N := by simpa [Nat.mul_add, Nat.add_assoc] using inside
    have lowered (i : ℕ) (hi : i ≤ k) : diff p x k (j + p + i) = 0 := by
      have E := difference_equation x q a H p N rec period k (j + i) (by omega)
      rw [Z i (by omega), show j + i + 1 = j + (i + 1) by omega, Z (i + 1) (by omega), mul_zero, zero_add] at E
      have nz : ((k : ℤ) + 1) * H ≠ 0 := ne_of_gt (mul_pos (by positivity) hH)
      rw [show j + p + i = j + i + p by omega]
      exact (mul_eq_zero.mp E.symm).resolve_left nz
    have tail : j + p + k * (p + 1) < N := by
      simp only [Nat.succ_mul] at inside
      omega
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (j + p) tail lowered

private theorem period_iter (q : ℕ → ℤ) (H : ℤ) (p N : ℕ)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H) :
    ∀ m i : ℕ, i + m * p < N → q (i + m * p) = q i + (m : ℤ) * H := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro i inside
    rw [Nat.succ_mul, ← Nat.add_assoc] at inside ⊢
    rw [period _ inside, ih i (by omega), Nat.cast_succ]
    ring

/-- In a block with periodic quotient increments of period `p` and positive net
increment `H`, more than `(3p+2)k+4p` positive states require `B ≥ 2^k`. -/
theorem periodic_progression_length (x q : ℕ → ℤ) (a H B : ℤ) (p N K : ℕ)
    (hH : 0 < H) (qpos : ∀ j < N, 0 < q j) (pos : ∀ j < N, 0 < x j)
    (upper : ∀ j < N, x j ≤ B) (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H)
    (length : (3 * p + 2) * K + 4 * p < N) : (2 : ℤ) ^ K ≤ B := by
  let J := (2 * K + 4) * p
  have L : J + K + K * (p + 1) < N := by
    dsimp [J]
    nlinarith only [length]
  have large (j : ℕ) (Jj : J ≤ j) (jN : j < N) : 2 * ((K : ℤ) * H + 2) ≤ q j := by
    have eq : j - J + (2 * K + 4) * p = j := Nat.sub_add_cancel Jj
    have E := period_iter q H p N period (2 * K + 4) (j - J) (by rwa [eq])
    rw [eq] at E
    have Q := qpos (j - J) (by omega)
    push_cast at E
    nlinarith
  by_contra! small
  have Z (i : ℕ) (hi : i ≤ K) : diff p x K (J + i) = 0 := by
    have C := contraction x q a H B p N K J hH pos upper rec period large K le_rfl (J + i) (by omega) (by omega)
    by_contra! nz
    have abs1 : 1 ≤ |diff p x K (J + i)| := by have := abs_pos.mpr nz; omega
    have F := mul_le_mul_of_nonneg_left abs1 (show 0 ≤ (2 : ℤ)^K by positivity)
    simp only [mul_one] at F
    omega
  have X := zero_descent x q a H p N hH rec period K J (by omega) Z
  have index : J + K * p < N := by
    simp only [Nat.mul_add, Nat.mul_one] at L
    omega
  have xp : 0 < x (J + K * p) := pos _ index
  omega

/-- A natural-number version giving the explicit logarithmic bound directly. -/
theorem periodic_progression_log_length (x q : ℕ → ℕ) (a H B p N : ℕ)
    (hH : 0 < H) (qpos : ∀ j < N, 0 < q j) (pos : ∀ j < N, 0 < x j)
    (upper : ∀ j < N, x j ≤ B) (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (period : ∀ i : ℕ, i + p < N → q (i + p) = q i + H) :
    N ≤ (3 * p + 2) * (Nat.log 2 B + 1) + 4 * p := by
  by_contra! length
  have T := periodic_progression_length (fun i => (x i : ℤ)) (fun i => (q i : ℤ))
    (a : ℤ) (H : ℤ) (B : ℤ) p N (Nat.log 2 B + 1) (by exact_mod_cast hH)
    (fun j hj => by exact_mod_cast qpos j hj) (fun j hj => by exact_mod_cast pos j hj)
    (fun j hj => by exact_mod_cast upper j hj) (fun i hi => by exact_mod_cast rec i hi)
    (fun i hi => by exact_mod_cast period i hi) length
  have A : 2 ^ (Nat.log 2 B + 1) ≤ B := by exact_mod_cast T
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) B).not_ge A

end PiercePeriodic

namespace PierceAlternating

/-- Signed forward difference, with the convention `D x j = x j - x (j+1)`. -/
def diff (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => x j
  | k + 1, j => diff x k j - diff x k (j + 1)

private def delt (f : ℕ → ℤ) (j : ℕ) : ℤ := f j - f (j + 1)
private def shift (f : ℕ → ℤ) (j : ℕ) : ℤ := f (j + 1)

private lemma diff_delt (f : ℕ → ℤ) (k j : ℕ) : diff (delt f) k j = diff f (k + 1) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]

private lemma diff_shift (f : ℕ → ℤ) (k j : ℕ) : diff (shift f) k j = diff f k (j + 1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [diff, ih]

private lemma diff_add (f g : ℕ → ℤ) (k j : ℕ) : diff (f + g) k j = diff f k j + diff g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

private lemma diff_neg (f : ℕ → ℤ) (k j : ℕ) : diff (-f) k j = - diff f k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

private lemma diff_mul (f g : ℕ → ℤ) (k j : ℕ) : diff (f * g) (k + 1) j =
    diff (f * delt g) k j + diff (delt f * shift g) k j := by
  have E : delt (f * g) = f * delt g + delt f * shift g := by
    ext i; simp only [delt, shift, Pi.mul_apply, Pi.add_apply]; ring
  rw [← diff_delt, E, diff_add]

private def CM (f : ℕ → ℤ) (j k : ℕ) : Prop :=
  ∀ r i : ℕ, j ≤ i → i + r ≤ j + k → 0 ≤ diff f r i

private theorem product_nonnegative (k : ℕ) (f g : ℕ → ℤ) (j : ℕ)
    (hf : CM f j k) (hg : CM g j k) : 0 ≤ diff (f * g) k j := by
  induction k generalizing f g j with
  | zero =>
    exact mul_nonneg (hf 0 j le_rfl (by omega)) (hg 0 j le_rfl (by omega))
  | succ k ih =>
    rw [diff_mul]
    apply add_nonneg
    · apply ih
      · intro r i L R; exact hf r i L (by omega)
      · intro r i L R; rw [diff_delt]; exact hg (r + 1) i L (by omega)
    · apply ih
      · intro r i L R; rw [diff_delt]; exact hf (r + 1) i L (by omega)
      · intro r i L R; rw [diff_shift]; exact hg r (i + 1) (by omega) (by omega)

private theorem product_leading_bound (k : ℕ) (f g : ℕ → ℤ) (j : ℕ)
    (hf : CM (-delt f) j k)
    (hg : ∀ r i : ℕ, r ≤ k → j ≤ i → i + r ≤ j + k + 1 → 0 ≤ diff g r i) :
    diff (f * g) (k + 1) j ≤ f j * diff g (k + 1) j + delt f j * diff g k (j + 1) := by
  induction k generalizing f g j with
  | zero => rw [diff_mul]; rfl
  | succ k ih =>
    rw [diff_mul]
    have A := ih f (delt g) j (fun r i L R => hf r i L (by omega)) (by
      intro r i rk L R; rw [diff_delt]; exact hg (r + 1) i (by omega) L (by omega))
    simp only [diff_delt] at A
    have B := product_nonnegative (k + 1) (-delt f) (shift g) j hf (by
      intro r i L R; rw [diff_shift]; exact hg r (i + 1) (by omega) (by omega) (by omega))
    rw [neg_mul, diff_neg] at B
    linarith

private theorem diff_congr (k : ℕ) (f g : ℕ → ℤ) (j : ℕ)
    (same : ∀ i, j ≤ i → i ≤ j + k → f i = g i) : diff f k j = diff g k j := by
  induction k generalizing j with
  | zero => exact same j le_rfl (by omega)
  | succ k ih =>
    dsimp only [diff]
    rw [ih j (fun i L R => same i L (by omega)), ih (j + 1) (fun i L R => same i (by omega) (by omega))]

private lemma diff_const (a : ℤ) (k j : ℕ) : diff (fun _ => a) (k + 1) j = 0 := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih => exact sub_eq_zero.mpr ((ih j).trans (ih (j + 1)).symm)

/-- `D f j = f j - f(j+1)`. Strictly increasing quotients with `D^s q ≤ 0`
through the specified order force positive integral differences of the remainders. -/
theorem positive_differences_upto (x q : ℕ → ℤ) (a : ℤ) (N K : ℕ)
    (qpos : ∀ i < N, 0 < q i) (pos : ∀ i < N, 0 < x i)
    (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (inc : ∀ i : ℕ, i + 1 < N → q i < q (i + 1))
    (alt : ∀ s i : ℕ, s < K → i + s + 1 < N → diff q (s + 1) i ≤ 0) :
    ∀ k j : ℕ, k ≤ K → j + 2 * k < N → 0 < diff x k j := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j kK inside
    rcases k with _ | k
    · exact pos j (by omega)
    have A := product_leading_bound k q x j (by
        intro r i L R; rw [diff_neg, diff_delt]; exact neg_nonneg.mpr (alt r i (by omega) (by omega))) (by
        intro r i rk L R; exact (ih r (by omega) i (by omega) (by omega)).le)
    have E := diff_congr (k + 1) (q * x + shift x) (fun _ => a) j
      (fun i L R => rec i (by omega))
    rw [diff_add, diff_shift, diff_const] at E
    change diff (q * x) (k + 1) j + (diff x k (j + 1) - diff x k (j + 2)) = 0 at E
    have I₁ := ih k (by omega) (j + 1) (by omega) (by omega)
    have I₂ := ih k (by omega) (j + 2) (by omega) (by omega)
    have C : 0 ≤ -(delt q j) - 1 := by dsimp [delt]; have := inc j (by omega); omega
    have P := mul_nonneg C I₁.le
    have Q := qpos j (by omega)
    by_contra! Z
    have Z' := mul_nonpos_of_nonneg_of_nonpos Q.le Z
    nlinarith only [A, E, P, I₂, Z']

/-- A finite triangle of positive integral differences forces the corresponding
binomial coefficient as a lower bound. -/
theorem binomial_of_positive_differences (x : ℕ → ℤ) (N K : ℕ)
    (pos : ∀ r j : ℕ, r ≤ K → j + 2 * r < N → 0 < diff x r j) :
    ∀ m k j s : ℕ, s + k ≤ K → j + m + 2 * s + k < N →
      (Nat.choose m k : ℤ) ≤ diff x s j := by
  intro m
  induction m with
  | zero =>
    intro k j s cap inside
    have P := pos s j (by omega) (by omega)
    cases k <;> simp <;> omega
  | succ m ih =>
    intro k j s cap inside
    cases k with
    | zero =>
      have P := pos s j (by omega) (by omega)
      simpa using (show (1 : ℤ) ≤ diff x s j by omega)
    | succ k =>
      have A := ih k j (s + 1) (by omega) (by omega)
      have B := ih (k + 1) (j + 1) s (by omega) (by omega)
      have E : diff x s j = diff x (s + 1) j + diff x s (j + 1) := by simp [diff]
      rw [Nat.choose_succ_succ, Nat.cast_add]
      linarith

/-- Sign control only through order `K` already bounds the block length by the
inverse of a binomial coefficient. -/
theorem alternating_progression_binomial (x q : ℕ → ℤ) (a : ℤ) (N K M : ℕ)
    (qpos : ∀ i < N, 0 < q i) (pos : ∀ i < N, 0 < x i)
    (rec : ∀ i < N, q i * x i + x (i + 1) = a)
    (inc : ∀ i : ℕ, i + 1 < N → q i < q (i + 1))
    (alt : ∀ s i : ℕ, s < K → i + s + 1 < N → diff q (s + 1) i ≤ 0)
    (inside : M + K < N) : (Nat.choose M K : ℤ) ≤ x 0 := by
  have P := positive_differences_upto x q a N K qpos pos rec inc alt
  exact binomial_of_positive_differences x N K P M K 0 0 (by omega) (by omega)

end PierceAlternating

namespace PiercePairs

private def forward (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | k + 1, j => forward f k (j + 1) - forward f k j

/-- Finite differences of integer quotients by a decreasing affine denominator. -/
private theorem reciprocal_difference (y z : ℕ → ℤ) (m d : ℤ) (N : ℕ)
    (aff : ∀ j < N, y (j + 1) + d = y j) (prod : ∀ j ≤ N, y j * z j = m) :
    ∀ k j : ℕ, j + k + 1 ≤ N → y (j + k + 1) * forward z (k + 1) j =
      ((k : ℤ) + 1) * d * forward z k j := by
  intro k
  induction k with
  | zero =>
    intro j inside
    have A := prod j (by omega)
    have B := prod (j + 1) (by omega)
    have U := aff j (by omega)
    simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul, forward]
    linear_combination B - A - z j * U
  | succ k ih =>
    intro j inside
    have A := ih j (by omega)
    have B := ih (j + 1) (by omega)
    have Y := aff (j + k + 1) (by omega)
    rw [show j + 1 + k + 1 = j + k + 1 + 1 by omega] at B
    rw [← Y] at A
    have D : forward z (k + 1) j = forward z k (j + 1) - forward z k j := rfl
    change y (j + k + 1 + 1) * (forward z (k + 1) (j + 1) - forward z (k + 1) j) = _
    push_cast
    linear_combination B - A - (((k : ℤ) + 1) * d) * D

private theorem reciprocal_positive (y z : ℕ → ℤ) (m d : ℤ) (N : ℕ)
    (hd : 0 < d) (yp : ∀ j ≤ N, 0 < y j) (zp : ∀ j ≤ N, 0 < z j)
    (aff : ∀ j < N, y (j + 1) + d = y j) (prod : ∀ j ≤ N, y j * z j = m) :
    ∀ k j : ℕ, j + k ≤ N → 0 < forward z k j := by
  intro k j inside
  induction k with
  | zero => exact zp j (by omega)
  | succ k ih =>
    have E := reciprocal_difference y z m d N aff prod k j (by omega)
    have R := mul_pos (mul_pos (by positivity : 0 < (k : ℤ) + 1) hd) (ih (by omega))
    by_contra! nonpos
    have L := mul_nonpos_of_nonneg_of_nonpos (yp (j + k + 1) (by omega)).le nonpos
    exact (not_lt_of_ge L) (E.symm ▸ R)

private theorem exponential_of_positive (z : ℕ → ℤ) (N : ℕ)
    (positive : ∀ k j : ℕ, j + k ≤ N → 0 < forward z k j) : (2 : ℤ) ^ N ≤ z N := by
  have grow (l r j : ℕ) (inside : j + l + r ≤ N) : (2 : ℤ) ^ l ≤ forward z r (j + l) := by
    induction l generalizing r with
    | zero =>
      simpa only [pow_zero, Nat.add_zero] using
        (show (1 : ℤ) ≤ forward z r j by have := positive r j (by omega); omega)
    | succ l ih =>
      have A := ih r (by omega)
      have B := ih (r + 1) (by omega)
      change (2 : ℤ) ^ (l + 1) ≤ forward z r (j + l + 1)
      change (2 : ℤ) ^ l ≤ forward z r (j + l + 1) - forward z r (j + l) at B
      rw [pow_succ]; omega
  simpa [forward] using grow N 0 0 (by omega)

/-- If all the terms of a decreasing arithmetic progression of positive
integers divide `m`, its last quotient is at least `2^N` for `N+1` terms. -/
theorem divisor_progression_exponential (y z : ℕ → ℤ) (m d : ℤ) (N : ℕ)
    (hd : 0 < d) (yp : ∀ j ≤ N, 0 < y j) (zp : ∀ j ≤ N, 0 < z j)
    (aff : ∀ j < N, y (j + 1) + d = y j) (prod : ∀ j ≤ N, y j * z j = m) :
    (2 : ℤ) ^ N ≤ z N :=
  exponential_of_positive z N (reciprocal_positive y z m d N hd yp zp aff prod)

private theorem scaled_difference (q : ℕ → ℤ) (d e : ℤ) (k j : ℕ) :
    forward (fun i => d * q i + e) (k + 1) j = d * forward q (k + 1) j := by
  induction k generalizing j with
  | zero => simp only [forward]; ring
  | succ k ih =>
    change forward _ (k + 1) (j + 1) - forward _ (k + 1) j =
      d * (forward q (k + 1) (j + 1) - forward q (k + 1) j)
    rw [ih (j + 1), ih j]; ring

private theorem fixed_drop (f : ℕ → ℤ) (d : ℤ) (N : ℕ) (step : ∀ j < N, f (j + 1) + d = f j) :
    ∀ j ≤ N, f j = f 0 - (j : ℤ) * d := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro inside
    have E := step j (by omega)
    have I := ih (by omega)
    push_cast
    linarith

/-- Any arithmetic progression in the pairs of consecutive remainders has an
exponentially growing final quotient. The sampled pairs need not be consecutive. -/
theorem remainder_pairs_quotient_exponential (y r q : ℕ → ℕ) (a d e N : ℕ) (hd : 0 < d)
    (yp : ∀ j ≤ N, 0 < y j) (qp : ∀ j ≤ N, 0 < q j)
    (division : ∀ j ≤ N, q j * y j + r j = a)
    (drop_y : ∀ j < N, y (j + 1) + d = y j) (drop_r : ∀ j < N, r (j + 1) + e = r j) :
    2 ^ N ≤ q N := by
  let Y (j : ℕ) : ℤ := y j
  let R (j : ℕ) : ℤ := r j
  have Dy (j : ℕ) (hj : j < N) : Y (j + 1) + d = Y j := by dsimp [Y]; exact_mod_cast drop_y j hj
  have Dr (j : ℕ) (hj : j < N) : R (j + 1) + e = R j := by dsimp [R]; exact_mod_cast drop_r j hj
  let Z (j : ℕ) : ℤ := (d : ℤ) * q j + e
  let m : ℤ := (d : ℤ) * ((a : ℤ) - R 0) + (e : ℤ) * Y 0
  have factor (j : ℕ) (hj : j ≤ N) : Y j * Z j = m := by
    have B : (q j : ℤ) * Y j + R j = a := by dsimp [Y, R]; exact_mod_cast division j hj
    have U := fixed_drop Y d N Dy j hj
    have V := fixed_drop R e N Dr j hj
    dsimp [m, Z]
    linear_combination (d : ℤ) * B + (e : ℤ) * U - (d : ℤ) * V
  have positive := reciprocal_positive Y Z m d N (by exact_mod_cast hd)
    (fun j hj => by dsimp [Y]; exact_mod_cast yp j hj) (by
      intro j hj; dsimp [Z]; have : (0 : ℤ) < (q j : ℤ) := by exact_mod_cast qp j hj
      positivity) Dy factor
  have P (k j : ℕ) (inside : j + k ≤ N) : 0 < forward (fun i => (q i : ℤ)) k j := by
    rcases k with _ | k
    · change (0 : ℤ) < (q j : ℤ); exact_mod_cast qp j (by omega)
    · have E := positive (k + 1) j inside
      change 0 < forward (fun i => (d : ℤ) * (q i : ℤ) + e) (k + 1) j at E
      rw [scaled_difference (fun i => (q i : ℤ))] at E
      by_contra! nonpos
      exact E.not_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) nonpos)
  have exp := exponential_of_positive (fun i => (q i : ℤ)) N P
  exact_mod_cast exp

end PiercePairs

#print axioms PiercePeriodic.periodic_progression_log_length
#print axioms PierceAlternating.alternating_progression_binomial
#print axioms PiercePairs.remainder_pairs_quotient_exponential
