import LatticeColoring.DyadicLines

/-! A fourth-root gap theorem for each individual greedy bin 3, 4 and 5.
The estimate is stated with an integer majorant of the fourth root so that
the numerical bound can be applied without real-number approximations. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518

private def Axis (k u : ℕ) : Prop :=
  (k=3 ∧ u%4=1) ∨ (k=4 ∧ u%4=0) ∨ (k=5 ∧ u%4=2)

private theorem choose_axis {k r : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) (hr : 4 ≤ r) :
    ∃ u : ℕ, 0 < u ∧ u ≤ r ∧ r < u+4 ∧ Axis k u := by
  unfold Axis
  rcases (by omega : k=3 ∨ k=4 ∨ k=5) with h|h|h
  · exact ⟨4*((r-1)/4)+1, by omega⟩
  · exact ⟨4*(r/4), by omega⟩
  · exact ⟨4*((r-2)/4)+2, by omega⟩

private theorem choose_point {k u : ℕ} (axis : Axis k u) (w : ℕ) :
    ∃ (t : ℕ) (x y : ℤ), w < t ∧ t ≤ w+4 ∧ x+y = u ∧ x-y = t ∧ Class (sq x y) k := by
  let a : ℤ := ↑(u/4)
  have ha : a = ↑(u/4) := rfl
  rcases axis with ⟨h,res⟩|⟨h,res⟩|⟨h,res⟩
  · let b : ℤ := ↑((w+3)/4)
    have hb : b = ↑((w+3)/4) := rfl
    refine ⟨4*((w+3)/4)+1, 2*a+2*b+1, 2*a-2*b, by omega, by omega,
      by omega, by omega, Or.inl ⟨h,?_⟩⟩
    have parity := sq_mod (2*a+2*b+1) (2*a-2*b)
    omega
  · let b : ℤ := ↑((w+2)/4)
    have hb : b = ↑((w+2)/4) := rfl
    refine ⟨4*((w+2)/4)+2, 2*a+2*b+1, 2*a-2*b-1, by omega, by omega,
      by omega, by omega, Or.inr (Or.inl ⟨h,?_⟩)⟩
    have eq : (sq (2*a+2*b+1) (2*a-2*b-1) : ℤ) =
        8*(a^2+b^2+b)+2 := by rw [sq_cast]; ring
    omega
  · let b : ℤ := ↑((w+2)/4)
    have hb : b = ↑((w+2)/4) := rfl
    refine ⟨4*((w+2)/4)+2, 2*a+2*b+2, 2*a-2*b, by omega, by omega,
      by omega, by omega, Or.inr (Or.inr ⟨h,?_⟩)⟩
    have eq : (sq (2*a+2*b+2) (2*a-2*b) : ℤ) =
        8*(a^2+b^2+a+b)+4 := by rw [sq_cast]; ring
    omega

/-- The residual distance along the tangent direction is at most 27z/8. -/
private theorem tangent_bound {N r u w z : ℕ}
    (size : N ≤ z^4) (below : r^2 ≤ 2*N) (above : 2*N < (r+1)^2)
    (near : r < u+4) (pos : 4 ≤ r) (small : w^2+u^2 ≤ 2*N) : 8*w ≤ 27*z := by
  have rbound : 12*r ≤ 17*z^2 := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h.le 2
    have nz : 0 < z := by
      by_contra! hz
      have zero : z=0 := by omega
      rw [zero] at size
      norm_num at size
      nlinarith
    nlinarith [show 0 < z^4 by positivity]
  have d : w^2 < 8*r := by
    have e := Nat.pow_le_pow_left (show r-3 ≤ u by omega) 2
    have id : r-3+3 = r := by omega
    nlinarith [congrArg (fun n : ℕ => n^2) id]
  by_contra! h
  have sq := Nat.pow_le_pow_left h.le 2
  nlinarith

/-- A diagonal scan nearly tangent to the circle of squared radius N. -/
theorem scan (g : greedy f) {k N z : ℕ}
    (hk : 3 ≤ k ∧ k ≤ 5) (low : 128 ≤ N) (size : N ≤ z^4) :
    ∃ n : ℕ, N < n ∧ n ≤ N + 68*z + 200 ∧ f n = k := by
  let r := (2*N).sqrt
  have r1 : r^2 ≤ 2*N := Nat.sqrt_le' _
  have r2 : 2*N < (r+1)^2 := Nat.lt_succ_sqrt' _
  have pr : 4 ≤ r := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨u,pu,ur,ru,axis⟩ := choose_axis hk pr
  have d : u^2 ≤ 2*N := le_trans (Nat.pow_le_pow_left ur 2) r1
  let w := (2*N-u^2).sqrt
  have w1 : w^2+u^2 ≤ 2*N := by
    have h : w^2 ≤ 2*N-u^2 := Nat.sqrt_le' _
    omega
  have w2 : 2*N < (w+1)^2 + u^2 := by
    have h : 2*N-u^2 < (w+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have bound := tangent_bound size r1 r2 ru pr w1
  obtain ⟨t,x,y,wt,tw,sum,sub,cl⟩ := choose_point axis w
  have eq (i : ℕ) : 2*diag x y i = u^2 + (t+4*i)^2 := by
    have e := diag_cast x y i
    rw [sum, sub] at e
    exact_mod_cast e
  have start : N < sq x y := by
    have e := eq 0
    simp [diag] at e
    have := Nat.pow_le_pow_left (show w+1 ≤ t by omega) 2
    omega
  obtain ⟨i,lt,color⟩ := five_target (x:=x) (y:=y) g (by omega) (by omega) (by omega) cl
  refine ⟨diag x y i,?_,?_,color⟩
  · have e := eq i
    have := Nat.pow_le_pow_left (show w+1 ≤ t+4*i by omega) 2
    omega
  · have e := eq i
    have := Nat.pow_le_pow_left (show t+4*i ≤ w+20 by omega) 2
    nlinarith

end HamiltonBins.Dyadic

namespace HamiltonBins
open OMA.S_oeis_a382518 LatticeBins

private theorem small_hit {f : ℕ → ℕ} (g : greedy f) {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) :
    ∃ n : ℕ, 128 < n ∧ n ≤ 200 ∧ f n = k := by
  rcases (by omega : k=3 ∨ k=4 ∨ k=5) with h|h|h
  · have v := greedy_value_of_certificate (n:=137) g (by decide) (by decide)
    have t : lookup 137=3 := by decide +kernel
    exact ⟨137, by omega⟩
  · have v := greedy_value_of_certificate (n:=130) g (by decide) (by decide)
    have t : lookup 130=4 := by decide +kernel
    have cls := dyadic_bins (n:=130) g (by decide) (by omega)
    exact ⟨130, by omega⟩
  · have v := greedy_value_of_certificate (n:=148) g (by decide) (by decide)
    have t : lookup 148=4 := by decide +kernel
    have cls := dyadic_bins (n:=148) g (by decide) (by omega)
    exact ⟨148, by omega⟩

/-- Every bin 3, 4 or 5 meets the indicated short interval. Here z can be
the ceiling of the fourth root of N. -/
theorem fourth_root_gap {f : ℕ → ℕ} (g : greedy f) {k N z : ℕ}
    (hk : 3 ≤ k ∧ k ≤ 5) (size : N ≤ z^4) :
    ∃ n : ℕ, N < n ∧ n ≤ N + 68*z + 200 ∧ f n = k := by
  by_cases low : 128 ≤ N
  · exact Dyadic.scan g hk low size
  · obtain ⟨n,lo,hi,eq⟩ := small_hit g hk
    exact ⟨n,by omega,by omega,eq⟩

theorem explicit_gap {f : ℕ → ℕ} (g : greedy f) {k N : ℕ}
    (hk : 3 ≤ k ∧ k ≤ 5) :
    ∃ n : ℕ, N < n ∧ n ≤ N + 68*(N.sqrt.sqrt+1) + 200 ∧ f n = k := by
  apply fourth_root_gap g hk
  have h : N < (N.sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have q : N.sqrt < (N.sqrt.sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have := Nat.pow_le_pow_left (show N.sqrt+1 ≤ (N.sqrt.sqrt+1)^2 by omega) 2
  nlinarith

end HamiltonBins

#print axioms HamiltonBins.fourth_root_gap
#print axioms HamiltonBins.explicit_gap
