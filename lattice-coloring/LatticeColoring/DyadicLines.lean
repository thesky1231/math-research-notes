import LatticeColoring.DyadicBins

/-! An arithmetic progression on a diagonal forces a member of a prescribed
bin in every block of five terms. The resulting parabolic scan has width
of order N^(1/4) near a circle of squared radius N. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518 LatticeBins

variable {f : ℕ → ℕ}

/-- The i-th squared norm on a line of step (2,−2). -/
def diag (x y : ℤ) (i : ℕ) := sq (x+2*i) (y-2*i)

theorem diag_cast (x y : ℤ) (i : ℕ) :
    2 * (diag x y i : ℤ) = (x+y)^2 + (x-y+4*i)^2 := by
  unfold diag
  rw [sq_cast]
  ring

theorem diag_strict {x y : ℤ} (ord : y ≤ x) {i j : ℕ} (lt : i < j) :
    diag x y i < diag x y j := by
  have nonneg : 0 ≤ x-y+4*i := by omega
  have bigger : x-y+4*i < x-y+4*j := by omega
  have sq_lt := pow_lt_pow_left₀ bigger nonneg (by decide : (2:ℕ) ≠ 0)
  have a := diag_cast x y i
  have b := diag_cast x y j
  omega

private theorem connector72 (g : greedy f) : f 72 = 2 := by
  have t := greedy_value_of_certificate (n:=72) g (by decide) (by decide)
  have u : lookup 72 = 2 := by decide +kernel
  omega

private theorem connector128 (g : greedy f) : f 128 = 1 := by
  have t := greedy_value_of_certificate (n:=128) g (by decide) (by decide)
  have u : lookup 128 = 1 := by decide +kernel
  omega

private theorem diag_excludes (g : greedy f) {x y : ℤ} (positive : 0 < x+y)
    (ord : y ≤ x) (large : 128 < sq x y) (i d j : ℕ) (pd : 0 < d)
    (bound : 8*d^2 ≤ 128) (pj : 0 < j) (color : f (8*d^2)=j) :
    ¬ (f (diag x y i)=j ∧ f (diag x y (i+d))=j) := by
  rintro ⟨u,v⟩
  have hi : 128 < diag x y i := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simpa [h,diag] using large
    · have t := diag_strict ord h
      simp [diag] at t
      unfold diag
      omega
  have lt := diag_strict (x:=x) (y:=y) ord (show i < i+d by omega)
  have det : (x+2*(i:ℤ))*(y-2*↑(i+d)) ≠ (y-2*(i:ℤ))*(x+2*↑(i+d)) := by
    intro e
    push_cast at e
    have p : 0 < (d:ℤ)*(x+y) := by positivity
    linarith
  have t := tri_sq det
  have eq : sq ((x+2*i)-(x+2*↑(i+d))) ((y-2*i)-(y-2*↑(i+d))) = 8*d^2 := by
    apply Nat.cast_injective (R:=ℤ)
    rw [sq_cast]
    push_cast
    ring
  rw [eq] at t
  exact no_monochrome (a:=diag x y i) (b:=diag x y (i+d)) (c:=8*d^2) g
    (by omega) (by omega) (by positivity) (by omega) (by omega) (by omega)
    pj t u v color

/-- In a block restricted to bins 1 and 2, the pairs (0,3) and (1,4)
would each contain an entry in bin 1. Every such pair of choices has
separation 1, 2 or 4, all of which are forbidden for bin 1. -/
theorem five (g : greedy f) {x y : ℤ} (positive : 0 < x+y)
    (ord : y ≤ x) (large : 128 < sq x y) :
    ∃ i : ℕ, i < 5 ∧ 3 ≤ f (diag x y i) := by
  by_contra! miss
  have pos (i : ℕ) : 0 < f (diag x y i) := by
    have pd : 0 < diag x y i := by
      rcases Nat.eq_zero_or_pos i with h|h
      · simp [h,diag]; omega
      · exact lt_trans (by simp [diag]; omega) (diag_strict ord h)
    exact ((g _ pd).1 (lattice_sq _ _)).1.1
  have gap1 (i : ℕ) := diag_excludes g positive ord large i 1 1
    (by decide) (by decide) (by decide) (bin8 g)
  have gap2 (i : ℕ) := diag_excludes g positive ord large i 2 1
    (by decide) (by decide) (by decide)
    ((common_seeds g (s:=1) (by decide)).one 32 (by decide))
  have gap4 := diag_excludes g positive ord large 0 4 1
    (by decide) (by decide) (by decide) (connector128 g)
  have opposite (i : ℕ) (lt : i < 2) :
      f (diag x y i)=1 ∨ f (diag x y (i+3))=1 := by
    have rule := diag_excludes g positive ord large i 3 2
      (by decide) (by decide) (by decide) (connector72 g)
    have a := miss i (by omega)
    have b := miss (i+3) (by omega)
    have c := pos i
    have d := pos (i+3)
    omega
  have a := opposite 0 (by decide)
  have b := opposite 1 (by decide)
  have p := gap1 0
  have q := gap2 1
  have r := gap1 3
  norm_num at a b p q r gap4
  tauto

/-- A class of squared lengths with exact 2-adic order 0, 1 or 2. -/
def Class (n k : ℕ) : Prop :=
  (k=3 ∧ ¬ 2 ∣ n) ∨ (k=4 ∧ 2 ∣ n ∧ ¬ 4 ∣ n) ∨
  (k=5 ∧ 4 ∣ n ∧ ¬ 8 ∣ n)

theorem diag_class {x y : ℤ} {k : ℕ} (cl : Class (sq x y) k) (i : ℕ) :
    Class (diag x y i) k := by
  have e : (diag x y i : ℤ) = (sq x y : ℤ) + 4*i*(x-y) + 8*i^2 := by
    unfold diag
    rw [sq_cast,sq_cast]
    ring
  have even : 2 ∣ sq x y → ∃ u : ℤ, x-y = 2*u := by
    have h := sq_mod x y
    intro h'
    exact ⟨(x-y)/2, by omega⟩
  unfold Class at cl ⊢
  by_cases p : 2 ∣ sq x y
  · obtain ⟨u,hu⟩ := even p
    rw [hu] at e
    have h : (diag x y i : ℤ) = (sq x y : ℤ) + 8*(i*u+i^2) := by linarith
    clear e even hu
    rcases cl with c|c|c
    · exact False.elim (c.2 p)
    · exact Or.inr (Or.inl ⟨c.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨c.1, by omega, by omega⟩)
  · have h : (diag x y i : ℤ) = (sq x y : ℤ) + 2*(2*i*(x-y)+4*i^2) := by linarith
    clear e even
    exact Or.inl ⟨by omega, by omega⟩

theorem five_target (g : greedy f) {x y : ℤ} (positive : 0 < x+y)
    (ord : y ≤ x) (large : 128 < sq x y) {k : ℕ} (cl : Class (sq x y) k) :
    ∃ i : ℕ, i < 5 ∧ f (diag x y i)=k := by
  obtain ⟨i,lt,hi⟩ := five g positive ord large
  have p : 0 < diag x y i := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h,diag]; omega
    · exact lt_trans (by simp [diag]; omega) (diag_strict ord h)
  have t := dyadic_bins g p hi
  have a := diag_class cl i
  unfold Class at a
  exact ⟨i,lt,by omega⟩

end HamiltonBins.Dyadic

#print axioms HamiltonBins.Dyadic.five_target
