import LatticeColoring.ThirdBin

namespace HamiltonBins
open OMA.S_oeis_a382518

/-- An odd representable squared length always fits in one of the first three bins. -/
theorem odd_represented_bin_le_three {f : ℕ → ℕ} (g : greedy f) {n : ℕ}
    (hn : Odd n) (l : latticeLength n) : 0 < f n ∧ f n ≤ 3 :=
  odd_allowed (n:=n+1) g (fun k hk _ c => positive_third_bin_is_odd g k hk c)
    (by omega) hn l

/-- All positive represented squared lengths in bins 4 and higher are even. -/
theorem higher_bin_is_even {f : ℕ → ℕ} (g : greedy f) {n : ℕ} (hn : 0 < n)
    (c : 4 ≤ f n) : Even n := by
  rcases Nat.even_or_odd n with e|o
  · exact e
  · by_cases l : latticeLength n
    · have h := (odd_represented_bin_le_three g o l).2
      omega
    · have h := (g n hn).2 l
      omega

end HamiltonBins

#print axioms HamiltonBins.higher_bin_is_even
