import LatticeColoring.DyadicWindows

/-! The two translated crosses interlace in a ten-cycle. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518

def interlace : Fin 5 → Point := ![(2,3),(0,1),(2,1),(2,-1),(4,1)]
def advance : Fin 5 → Fin 5 := ![1,2,3,4,0]

private theorem alternating (a b : Fin 5 → ℕ) (h : ∀ i, a i + b i ≤ 1)
    (h' : ∀ i, a (advance i) + b i ≤ 1) :
    (∑ i, a i) + (∑ i, b i) ≤ 4 ∨ (∑ i, a i) = 5 ∧ (∑ i, b i) = 0 ∨
      (∑ i, a i) = 0 ∧ (∑ i, b i) = 5 := by
  simp only [Fin.sum_univ_five]
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have d0 : a 1 + b 0 ≤ 1 := h' 0
  have d1 : a 2 + b 1 ≤ 1 := h' 1
  have d2 : a 3 + b 2 ≤ 1 := h' 2
  have d3 : a 4 + b 3 ≤ 1 := h' 3
  have d4 : a 0 + b 4 ≤ 1 := h' 4
  omega

variable {f : ℕ → ℕ} {x y : ℤ}

private theorem side (g : greedy f) (R : Regular x y) (T : Fin 5 → Point)
    (hp : ∀ i, Small (T i)) (link : ∀ i j, i ≠ j → Link 4 1 (T i) (T j)) :
    (∑ i, mark 1 (col f 4 x y (T i))) ≤ 1 ∧
    (∑ i, mark 1 (col f 4 x y (T i))) + (∑ i, mark 2 (col f 4 x y (T i))) +
      (∑ i, mark 5 (col f 4 x y (T i))) = 5 := by
  constructor
  · apply mark_one (fun i => col f 4 x y (T i))
    intro i j ne
    exact excluded (thirdLayer g) R (hp i) (hp j) (link i j ne) (by decide) (by decide)
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have total (i : Fin 5) := mark_total (thirdLayer g)
      (common_seeds g (by decide)) R (hp i)
    simp [total]

private theorem pair_bound (g : greedy f) (R : Regular x y) {p q : Point}
    (hp : Small p) (hq : Small q) (link : Link 4 2 p q) :
    mark 2 (col f 4 x y p) + mark 2 (col f 4 x y q) ≤ 1 := by
  have h := excluded (thirdLayer g) R hp hq link (by decide) (by decide)
  unfold mark
  split_ifs <;> omega

/-- At least four of the ten reduced odd vectors occur in bin 5. -/
theorem fifth_window (g : greedy f) (R : Regular x y) :
    4 ≤ (∑ i, mark 5 (col f 4 x y (crossA i))) +
        (∑ i, mark 5 (col f 4 x y (interlace i))) := by
  have A : ∀ i, Small (crossA i) := by decide +kernel
  have B : ∀ i, Small (interlace i) := by decide +kernel
  have first : ∀ i, Link 4 2 (crossA i) (interlace i) := by decide +kernel
  have second : ∀ i, Link 4 2 (crossA (advance i)) (interlace i) := by decide +kernel
  have left := side g R crossA A (by decide +kernel)
  have right := side g R interlace B (by decide +kernel)
  have cycle := alternating (fun i => mark 2 (col f 4 x y (crossA i)))
    (fun i => mark 2 (col f 4 x y (interlace i)))
    (fun i => pair_bound g R (A i) (B i) (first i))
    (fun i => pair_bound g R (A (advance i)) (B i) (second i))
  omega

end HamiltonBins.Dyadic

#print axioms HamiltonBins.Dyadic.fifth_window
