import LatticeColoring.BinPatterns
import LatticeColoring.Finite
import LatticeColoring.Existence
import LatticeColoring.Checkerboard

namespace HamiltonBins
open OMA.S_oeis_a382518 LatticeBins

private theorem seeds_of_greedy {f : ℕ → ℕ} (g : greedy f) : Seeds f := by
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact bin2 g | exact bin4 g | exact bin8 g | exact bin16 g | exact bin18 g | exact bin36 g
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl <;> first | exact bin10 g | exact bin20 g | exact bin40 g
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl <;> first | exact bin13 g | exact bin17 g | exact bin25 g | exact bin29 g

/-- Gordon Hamilton's second conjecture for every positive squared edge length. -/
theorem positive_third_bin_is_odd {f : ℕ → ℕ} (g : greedy f) :
    ∀ n : ℕ, 0 < n → f n = 3 → Odd n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hc
    by_contra failed
    rw [Nat.odd_iff] at failed
    have nEven : Even n := Nat.even_iff.mpr (by omega)
    by_cases bounded : n ≤ 200
    · exact small_no_even_three g hn bounded nEven hc
    have represented : latticeLength n := by
      by_contra not_lattice
      have zero := (g n hn).2 not_lattice
      omega
    obtain ⟨a,b,hab⟩ := represented
    obtain ⟨x,y,hyx,heq⟩ : ∃ x y : ℕ, y ≤ x ∧ x^2+y^2=n := by
      rcases le_total a b with h | h
      · exact ⟨b,a,h,by omega⟩
      · exact ⟨a,b,h,hab⟩
    have hx : 11 ≤ x := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left (show x ≤ 10 by omega) 2
      have h2 := Nat.pow_le_pow_left (show y ≤ 10 by omega) 2
      omega
    have eq : sq (x:ℤ) (y:ℤ)=n := by simpa [sq] using heq
    have parity : ((x:ℤ)+(y:ℤ))%2=0 := by
      have mod := sq_mod (x:ℤ) (y:ℤ)
      rw [eq] at mod
      omega
    apply exclude_frame (f:=f) (x:=(x:ℤ)) (y:=(y:ℤ)) _ (seeds_of_greedy g)
    refine ⟨g, by exact_mod_cast hx, by positivity, by exact_mod_cast hyx, parity, eq ▸ hc, ?_⟩
    intro k hk outer color
    exact ih k (eq ▸ outer) hk color

/-- With the zero index normalized, all entries in the third bin cross the checkerboard. -/
theorem third_bin_is_odd {f : ℕ → ℕ} (g : greedy f) (zero : f 0=0) (n : ℕ)
    (h : f n=3) : Odd n := by
  apply positive_third_bin_is_odd g n _ h
  by_contra! hz
  have : n=0 := by omega
  rw [this,zero] at h
  contradiction

theorem exists_greedy_with_odd_third_bin :
    ∃ f : ℕ → ℕ, greedy f ∧ (∀ n : ℕ, f n=3 → Odd n) :=
  ⟨canonicalBin,canonicalBin_greedy,third_bin_is_odd canonicalBin_greedy canonicalBin_zero⟩

/-- An edge in the third bin joins different colors in the usual coloring of ℤ². -/
theorem third_bin_joins_different_colors {f : ℕ → ℕ} (g : greedy f) (zero : f 0=0)
    {n : ℕ} (inThird : f n=3) {x y u v : ℤ}
    (dist : (x-u)^2+(y-v)^2 = (n:ℤ)) : (x+y)%2 ≠ (u+v)%2 :=
  (LatticeBins.odd_distance_iff_different_colors dist).mp (third_bin_is_odd g zero n inThird)

end HamiltonBins

#print axioms HamiltonBins.positive_third_bin_is_odd
#print axioms HamiltonBins.exists_greedy_with_odd_third_bin

#print axioms HamiltonBins.third_bin_joins_different_colors
