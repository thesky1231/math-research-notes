import LatticeColoring.DyadicBins

/-! Counting reduced odd displacements in translated finite configurations.
All exceptional centers lie in a fixed finite union of affine lines. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518 LatticeBins

variable {f : ℕ → ℕ} {s k : ℕ} {x y : ℤ}

/-- Outside finitely many lines, radial distances to all the small offsets
are distinct and each pair of rays spans a nondegenerate triangle. -/
def Regular (x y : ℤ) : Prop :=
  (x+y)%2 = 0 ∧ ∀ a b : ℤ, -12 ≤ a → a ≤ 12 → -12 ≤ b → b ≤ 12 →
    (a ≠ 0 ∨ b ≠ 0) → ¬ (-72 ≤ x*a+y*b ∧ x*a+y*b ≤ 72)

abbrev Small (p : Point) :=
  -6 ≤ p.1 ∧ p.1 ≤ 6 ∧ -6 ≤ p.2 ∧ p.2 ≤ 6 ∧ (p.1+p.2)%2=1

abbrev Link (s j : ℕ) (p q : Point) :=
  0 < gap p q ∧ s * gap p q ≤ 200 ∧ lookup (s * gap p q) = j

def mark (j n : ℕ) : ℕ := if n=j then 1 else 0

def col (f : ℕ → ℕ) (s : ℕ) (x y : ℤ) (p : Point) := f (s*ray x y p)

private theorem apart_small (R : Regular x y) {p q : Point}
    (hp : Small p) (hq : Small q) (pos : 0 < gap p q) : Apart x y p q := by
  have diff : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
    by_contra! e
    simp [gap,e.1,e.2,sq] at pos
  obtain ⟨a,b,c,d,_⟩ := hp
  obtain ⟨u,v,w,z,_⟩ := hq
  have square (i : ℤ) (lo : -6 ≤ i) (hi : i ≤ 6) : i^2 ≤ 36 := by nlinarith
  have prod (i j : ℤ) (li : -6 ≤ i) (ri : i ≤ 6) (lj : -6 ≤ j) (rj : j ≤ 6) :
      -36 ≤ i*j ∧ i*j ≤ 36 := by
    constructor <;> nlinarith [square i li ri, square j lj rj, sq_nonneg (i+j), sq_nonneg (i-j)]
  constructor
  · intro e
    apply R.2 (q.1-p.1) (q.2-p.2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have s1 := square _ a b
    have s2 := square _ c d
    have s3 := square _ u v
    have s4 := square _ w z
    have t1 := sq_nonneg p.1
    have t2 := sq_nonneg p.2
    have t3 := sq_nonneg q.1
    have t4 := sq_nonneg q.2
    omega
  · intro e
    apply R.2 (p.2-q.2) (q.1-p.1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e1 := prod _ _ c d u v
    have e2 := prod _ _ a b w z
    omega

theorem excluded (H : Layer f s k) (R : Regular x y) {p q : Point} {j : ℕ}
    (hp : Small p) (hq : Small q) (link : Link s j p q) (j1 : 0 < j) (j2 : j ≤ 2) :
    ¬(col f s x y p = j ∧ col f s x y q = j) := by
  obtain ⟨gp,lim,value⟩ := link
  have t := greedy_value_of_certificate H.greedy' (Nat.mul_pos H.scale.pos gp) lim
  exact no_pair H R.1 hp.2.2.2.2 hq.2.2.2.2 (apart_small R hp hq gp)
    gp j1 (by omega)

theorem mark_total (H : Layer f s k) (D : Seeds f s) (R : Regular x y)
    {p : Point} (hp : Small p) :
    mark 1 (col f s x y p) + mark 2 (col f s x y p) + mark k (col f s x y p) = 1 := by
  have c := H.choice (odd_ray R.1 hp.2.2.2.2) (lattice_sq _ _)
    (fun a pa _ => H.pure D a pa)
  have hk := H.first
  unfold mark col
  split_ifs <;> omega

theorem mark_one {n j : ℕ} (C : Fin n → ℕ)
    (forbid : ∀ i l, i ≠ l → ¬ (C i=j ∧ C l=j)) :
    (∑ i, mark j (C i)) ≤ 1 := by
  by_cases some : ∃ i, C i=j
  · obtain ⟨i,hi⟩ := some
    rw [Finset.sum_eq_single i]
    · simp [mark,hi]
    · intro l _ ne
      simp [mark,show C l ≠ j from fun e => forbid l i ne ⟨e,hi⟩]
    · simp
  · push Not at some
    simp [mark,some]

abbrev plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)

private theorem row_grid {m n : ℕ} (H : Layer f s k) (D : Seeds f s) (R : Regular x y)
    (A : Fin m → Point) (B : Fin n → Point)
    (small : ∀ i l, Small (plus (A i) (B l)))
    (one : ∀ i j, i ≠ j → Link s 1 (A i) (A j))
    (two : ∀ i j, i ≠ j → Link s 2 (B i) (B j)) :
    m*n ≤ n + m + ∑ i, ∑ l, mark k (col f s x y (plus (A i) (B l))) := by
  let C := fun i l => col f s x y (plus (A i) (B l))
  have row (l : Fin n) : (∑ i, mark 1 (C i l)) ≤ 1 := by
    apply mark_one (fun i => C i l)
    intro i j ne
    exact excluded H R (small i l) (small j l)
      (by simpa [Link,gap,plus] using one i j ne) (by decide) (by decide)
  have column (i : Fin m) : (∑ l, mark 2 (C i l)) ≤ 1 := by
    apply mark_one (C i)
    intro l r ne
    exact excluded H R (small i l) (small i r)
      (by simpa [Link,gap,plus] using two l r ne) (by decide) (by decide)
  have red : (∑ i, ∑ l, mark 1 (C i l)) ≤ n := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun l _ => row l)
  have blue : (∑ i, ∑ l, mark 2 (C i l)) ≤ m := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => column i)
  have total (i : Fin m) (l : Fin n) :
      mark 1 (C i l) + mark 2 (C i l) + mark k (C i l) = 1 :=
    mark_total H D R (small i l)
  have eq : (∑ i, ∑ l, (mark 1 (C i l) + mark 2 (C i l) + mark k (C i l))) = m*n := by
    simp [total]
  simp only [Finset.sum_add_distrib] at eq
  rw [← eq]
  exact Nat.add_le_add (Nat.add_le_add red blue) le_rfl

def crossA : Fin 5 → Point := ![(1,0),(3,0),(1,-2),(-1,0),(1,2)]
def crossB : Fin 5 → Point := ![(0,0),(3,1),(-3,-1),(1,-3),(-1,3)]
def squareB : Fin 4 → Point := ![(-2,0),(1,1),(-1,-3),(2,-2)]

/-- At least 15 of the 25 reduced odd vectors occur in bin 3. -/
theorem third_window (g : greedy f) (R : Regular x y) :
    15 ≤ ∑ i, ∑ l, mark 3 (col f 1 x y (plus (crossA i) (crossB l))) := by
  have t := row_grid (firstLayer g) (common_seeds g (by decide)) R crossA crossB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

/-- At least 11 of the 20 reduced odd vectors occur in bin 4. -/
theorem fourth_window (g : greedy f) (R : Regular x y) :
    11 ≤ ∑ i, ∑ l, mark 4 (col f 2 x y (plus (crossA i) (squareB l))) := by
  have t := row_grid (secondLayer g) (common_seeds g (by decide)) R crossA squareB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

end HamiltonBins.Dyadic

#print axioms HamiltonBins.Dyadic.third_window
#print axioms HamiltonBins.Dyadic.fourth_window
