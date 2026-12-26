import LatticeColoring.DyadicPatch

/-! A uniform statement of the exact 2-adic stratification of bins 3, 4, 5.
The qualifier 3 ≤ f n excludes nonlengths and the two initial greedy bins. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518

variable {f : ℕ → ℕ} {s k : ℕ}

/-- The nonlinear part of the proof requires only one strict separation bound. -/
private theorem separated {x y : ℤ} {p : Point} (big : 116 < sq x y)
    (small : norm p ≤ 29) : norm p < ray x y p := by
  have a := sq_cast x y
  have b := sq_cast p.1 p.2
  have c := sq_cast (x-p.1) (y-p.2)
  have bound : 4 * (norm p : ℤ) < (sq x y : ℤ) := by omega
  have z : (norm p : ℤ) < (ray x y p : ℤ) := by
    unfold norm at bound ⊢
    unfold ray
    linarith [sq_nonneg (x-2*p.1), sq_nonneg (y-2*p.2)]
  exact_mod_cast z

/-- Every layer satisfying the same finite tests consists only of odd reduced lengths. -/
theorem Layer.pure (H : Layer f s k) (D : Seeds f s) :
    ∀ d, 0 < d → f (s*d)=k → Odd d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro pd color
    have earlier : ∀ a, 0 < a → a < d → f (s*a)=k → Odd a :=
      fun a pa lt => ih a lt pa
    have ps := H.scale.pos
    have hk := H.first
    have ld : latticeLength d := by
      apply (H.scale.length d).mp
      by_contra fail
      have := (H.greedy' (s*d) (by positivity)).2 fail
      omega
    rcases Nat.even_or_odd d with even|odd
    · exfalso
      by_cases small : d ≤ 116
      · exact H.short D pd ld even small earlier color
      obtain ⟨x,y,hyx,eq⟩ : ∃ x y : ℕ, y≤x ∧ x^2+y^2=d := by
        obtain ⟨a,b,ab⟩ := ld
        rcases le_total a b with h|h
        · exact ⟨b,a,h,by omega⟩
        · exact ⟨a,b,h,ab⟩
      have hx : 8 ≤ x := by
        by_contra! h
        nlinarith
      have sum : 10 < x+y := by
        by_contra! h
        nlinarith
      have e : sq (x:ℤ) (y:ℤ) = d := by simpa [sq] using eq
      have par : ((x:ℤ)+y)%2=0 := by
        have t := sq_mod (x:ℤ) (y:ℤ)
        rw [e] at t
        have := Nat.even_iff.mp even
        omega
      rw [← e] at earlier color pd small
      obtain ⟨p,anchor,fw,hit⟩ := H.hit D (by exact_mod_cast hx)
        (by positivity) (by exact_mod_cast hyx) (by exact_mod_cast sum) par earlier
      have lim := anchor.2.1
      have pos : 0 < norm p := by
        have := anchor.1
        simp [starters] at this
        omega
      have sep := separated (by omega) lim (x:=(x:ℤ)) (y:=(y:ℤ))
      have short := fw.shorter
      have fp := H.opening D earlier anchor.1 (lattice_sq _ _) (by omega)
      exact H.forbid (a:=sq (x:ℤ) (y:ℤ)) (b:=norm p) (c:=ray x y p)
        pd pos (by omega) (by omega) (by omega) (by omega) (by omega)
        (tri_sq fw.2) color fp hit
    · exact odd

theorem secondLayer (g : greedy f) : Layer f 2 4 :=
  (firstLayer g).next ((firstLayer g).pure (common_seeds g (by decide)))

theorem thirdLayer (g : greedy f) : Layer f 4 5 :=
  (secondLayer g).next ((secondLayer g).pure (common_seeds g (by decide)))

theorem residualLayer (g : greedy f) : Layer f 8 6 :=
  (thirdLayer g).next ((thirdLayer g).pure (common_seeds g (by decide)))

theorem Layer.cut (H : Layer f s k) {n : ℕ} (pn : 0 < n) :
    k ≤ f n ↔ 3 ≤ f n ∧ s ∣ n := by
  constructor
  · intro high
    exact ⟨le_trans H.first high, H.divides n pn high⟩
  · rintro ⟨high,d,rfl⟩
    exact H.skips d (Nat.pos_of_mul_pos_left pn) high

end HamiltonBins.Dyadic

namespace HamiltonBins
open OMA.S_oeis_a382518 HamiltonBins.Dyadic

/-- Exact classification after removal of bins 1 and 2. -/
theorem dyadic_bins {f : ℕ → ℕ} (g : greedy f) {n : ℕ} (pn : 0 < n) (h : 3 ≤ f n) :
    (f n = 3 ↔ ¬ 2 ∣ n) ∧
    (f n = 4 ↔ 2 ∣ n ∧ ¬ 4 ∣ n) ∧
    (f n = 5 ↔ 4 ∣ n ∧ ¬ 8 ∣ n) ∧
    (6 ≤ f n ↔ 8 ∣ n) := by
  have a := (secondLayer g).cut pn
  have b := (thirdLayer g).cut pn
  have c := (residualLayer g).cut pn
  omega

/-- All lengths that reach bin 6 lie in the sublattice of squared scale 8. -/
theorem bin_six_or_above {f : ℕ → ℕ} (g : greedy f) {n : ℕ} (pn : 0 < n) :
    6 ≤ f n ↔ 3 ≤ f n ∧ 8 ∣ n :=
  (residualLayer g).cut pn

end HamiltonBins

#print axioms HamiltonBins.dyadic_bins
#print axioms HamiltonBins.bin_six_or_above
