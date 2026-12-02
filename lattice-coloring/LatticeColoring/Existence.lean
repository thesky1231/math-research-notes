import LatticeColoring.Definitions

open OMA.S_oeis_a382518

namespace LatticeBins

private theorem admissible_exists (f : ℕ → ℕ) (n : ℕ) : ∃ k, admissible f n k := by
  let m := (Finset.range n).sup f
  refine ⟨m+1, by omega, ?_⟩
  rintro ⟨a,b,_,hab,hbn,hfa,_,_⟩
  have ha : a ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h : f a ≤ m := Finset.le_sup (f := f) ha
  omega

private theorem admissible_congr {f g : ℕ → ℕ} {n k : ℕ}
    (eq : ∀ i, i<n → f i=g i) : admissible f n k ↔ admissible g n k := by
  unfold admissible
  constructor
  · rintro ⟨pos,unblocked⟩
    refine ⟨pos, ?_⟩
    rintro ⟨a,b,ha,hab,hbn,ga,gb,t⟩
    exact unblocked ⟨a,b,ha,hab,hbn,(eq a (by omega)).trans ga,(eq b hbn).trans gb,t⟩
  · rintro ⟨pos,unblocked⟩
    refine ⟨pos, ?_⟩
    rintro ⟨a,b,ha,hab,hbn,fa,fb,t⟩
    exact unblocked ⟨a,b,ha,hab,hbn,(eq a (by omega)).symm.trans fa,
      (eq b hbn).symm.trans fb,t⟩

private noncomputable def chooseBin (f : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if latticeLength n then Nat.find (admissible_exists f n) else 0

private theorem chooseBin_spec (f : ℕ → ℕ) (n : ℕ) :
    (latticeLength n → IsLeast {k | admissible f n k} (chooseBin f n)) ∧
    (¬ latticeLength n → chooseBin f n=0) := by
  classical
  constructor
  · intro hl
    simp only [chooseBin, if_pos hl]
    exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩
  · intro hl
    simp [chooseBin,hl]

/-- The least admissible positive bin is taken on lattice lengths; all other indices have value zero. -/
noncomputable def canonicalBin (n : ℕ) : ℕ :=
  if n=0 then 0 else chooseBin (fun i => if _h : i<n then canonicalBin i else 0) n
termination_by n

@[simp] theorem canonicalBin_zero : canonicalBin 0=0 := by rw [canonicalBin]; simp

theorem canonicalBin_greedy : greedy canonicalBin := by
  intro n hn
  let initialBins := fun i : ℕ => if i<n then canonicalBin i else 0
  have trim (i : ℕ) (hi : i<n) : initialBins i=canonicalBin i := by simp [initialBins,hi]
  have value : canonicalBin n=chooseBin initialBins n := by
    rw [canonicalBin]
    simp [show n≠0 by omega, initialBins]
  have h := chooseBin_spec initialBins n
  constructor
  · intro lat
    rw [value]
    have f := h.1 lat
    refine ⟨(admissible_congr trim).mp f.1, ?_⟩
    intro k hk
    exact f.2 ((admissible_congr trim).mpr hk)
  · intro notLat
    rw [value]
    exact h.2 notLat

theorem exists_greedy : ∃ bin : ℕ → ℕ, bin 0=0 ∧ greedy bin :=
  ⟨canonicalBin,canonicalBin_zero,canonicalBin_greedy⟩

end LatticeBins
