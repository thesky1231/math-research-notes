import LatticeColoring.DyadicScale
import LatticeColoring.Finite

/-! Only small values of the original greedy coloring are used. A separate
list gives actual triangles, at reduced scale, for all even lengths 20–116. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518 LatticeBins

def starters : List ℕ := [13,17,25,29,37,41]
def connectors : List ℕ := [2,4,8,16,32]

/-- The finite hypotheses shared by the first three scales. -/
structure Seeds (f : ℕ → ℕ) (s : ℕ) : Prop where
  low : ∀ n, 0<n → n≤18 → Even n → f (s*n) < 3
  one : ∀ n ∈ connectors, f (s*n) = 1
  two : f (s*10) = 2
  openers : ∀ n ∈ starters, 3 ≤ f (s*n)

variable {f : ℕ → ℕ} {s k : ℕ}

private theorem checked : ([1,2,4] : List ℕ).all (fun s =>
    (List.range 42).all (fun n => decide (s*n ≤ 200 ∧
      (n ≤ 18 → n%2 = 0 → lookup (s*n) < 3) ∧
      (n ∈ connectors → lookup (s*n) = 1) ∧
      (n = 10 → lookup (s*n) = 2) ∧
      (n ∈ starters → 3 ≤ lookup (s*n))))) = true := by decide +kernel

theorem common_seeds (g : greedy f) (hs : s ∈ ([1,2,4] : List ℕ)) : Seeds f s := by
  have ps : 0<s := by simp at hs; omega
  have values (n : ℕ) (pn : 0<n) (bn : n≤41) :
      (n ≤ 18 → n%2 = 0 → f (s*n) < 3) ∧
      (n ∈ connectors → f (s*n) = 1) ∧
      (n = 10 → f (s*n) = 2) ∧
      (n ∈ starters → 3 ≤ f (s*n)) := by
    obtain ⟨lim,h1,h2,h3,h4⟩ := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp checked s hs) n (List.mem_range.mpr (by omega)))
    have m := greedy_value_of_certificate g (by positivity) lim
    refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · have := h1 a b; omega
    · have := h2 a; omega
    · have := h3 a; omega
    · have := h4 a; omega
  constructor
  · intro n pn lim even
    exact (values n pn (by omega)).1 lim (Nat.even_iff.mp even)
  · intro n hn
    have h := hn
    simp [connectors] at h
    exact (values n (by omega) (by omega)).2.1 hn
  · exact (values 10 (by decide) (by decide)).2.2.1 rfl
  · intro n hn
    have h := hn
    simp [starters] at h
    exact (values n (by omega) (by omega)).2.2.2 hn

/-- Before any first exception the six openers are forced into the layer. -/
theorem Layer.opening (H : Layer f s k) (D : Seeds f s) {d m : ℕ}
    (earlier : ∀ a, 0<a → a<d → f (s*a)=k → Odd a)
    (seed : m ∈ starters) (lm : latticeLength m) (md : m<d) : f (s*m)=k := by
  have om : Odd m := by simp [starters] at seed; rw [Nat.odd_iff]; omega
  have options := H.choice om lm (fun a ha lt => earlier a ha (by omega))
  have high := D.openers m seed
  omega

private def pairs : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-3,-2, 1,-4), (-4,-1,-3, 4), (-4,-1, 0,-5), (-5, 0,-2,-5),
   (-3,-2,-3, 4), (-4,-3, 2,-5), (-5,-2,-4, 5), (-5,-2, 1,-6),
   (-4,-1,-1, 6), (-4,-3,-4, 5), (-4,-3,-2, 5), (-5, 0, 1,-6),
   (-5, 0, 2,-5), (-5,-2,-1, 6), (-4,-3, 5,-4), (-5,-2, 4,-5),
   (-3,-2, 4, 5), (-5,-2, 1, 6), (-5,-2, 5,-4), (-5, 0, 4,-5),
   (-6,-1, 4,-5)]

private def blocks (d : ℕ) (p : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (x,y,u,v) := p
  decide (sq x y ∈ starters ∧ sq u v ∈ starters ∧ 0<sq x y ∧
    sq x y < sq u v ∧ sq u v < d ∧ x*v ≠ y*u ∧ sq (x-u) (y-v) = d)

private theorem checked_pairs : (List.range 11).all (fun x =>
    (List.range 11).all (fun y =>
      let d := x^2+y^2
      decide (d≤18 ∨ 116<d ∨ d%2 ≠ 0) || pairs.any (blocks d))) = true := by
  decide +kernel

theorem Layer.short (H : Layer f s k) (D : Seeds f s) {d : ℕ}
    (pd : 0<d) (ld : latticeLength d) (ed : Even d) (limit : d ≤ 116)
    (earlier : ∀ a, 0<a → a<d → f (s*a)=k → Odd a) (color : f (s*d)=k) :
    False := by
  have hk := H.first
  by_cases small : d ≤ 18
  · have := D.low d pd small ed
    omega
  obtain ⟨x,y,rfl⟩ := ld
  have hx : x < 11 := by nlinarith
  have hy : y < 11 := by nlinarith
  have chk := List.all_eq_true.mp (List.all_eq_true.mp checked_pairs x
    (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
  have ok : pairs.any (blocks (x^2+y^2)) = true := by
    have flag : ¬(x^2+y^2≤18 ∨ 116<x^2+y^2 ∨ (x^2+y^2)%2 ≠ 0) := by
      have := Nat.even_iff.mp ed
      omega
    simpa only [flag, decide_false, Bool.false_or] using chk
  obtain ⟨⟨a,b,u,v⟩,_,t⟩ := List.any_eq_true.mp ok
  obtain ⟨ma,mb,pa,ab,bd,cross,eq⟩ := of_decide_eq_true t
  have fa := H.opening D earlier ma (lattice_sq a b) (by omega)
  have fb := H.opening D earlier mb (lattice_sq u v) bd
  have tri := tri_sq cross
  rw [eq] at tri
  exact H.forbid pa (by omega) pd (by omega) (by omega) (by omega) (by omega)
    tri fa fb color

end HamiltonBins.Dyadic
