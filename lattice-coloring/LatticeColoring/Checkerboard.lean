import LatticeColoring.Existence
open OMA.S_oeis_a382518

namespace LatticeBins

private theorem square_mod_two (t : ℤ) : t^2 % 2 = t % 2 := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h <;> simp [h]

/-- Parity of squared distance has exactly its usual checkerboard interpretation,
including edges whose endpoints have negative coordinates. -/
theorem odd_distance_iff_different_colors {x y u v : ℤ} {n : ℕ}
    (len : (x-u)^2+(y-v)^2 = (n:ℤ)) :
    Odd n ↔ (x+y)%2 ≠ (u+v)%2 := by
  have m := congrArg (fun z : ℤ => z%2) len
  change ((x-u)^2+(y-v)^2)%2 = (n:ℤ)%2 at m
  rw [Int.add_emod, square_mod_two, square_mod_two] at m
  constructor
  · rintro ⟨k,hk⟩
    omega
  · intro h
    exact ⟨n/2, by omega⟩

theorem greedy_unique_positive {f g : ℕ → ℕ} (hf : greedy f) (hg : greedy g) :
    ∀ n, 0<n → f n=g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases lat : latticeLength n
    · have congr (k : ℕ) : admissible f n k ↔ admissible g n k := by
        unfold admissible
        constructor
        · rintro ⟨p,nb⟩
          refine ⟨p, ?_⟩
          rintro ⟨a,b,ha,hab,hb,ca,cb,tri⟩
          exact nb ⟨a,b,ha,hab,hb,(ih a (by omega) ha).trans ca,
            (ih b hb (by omega)).trans cb,tri⟩
        · rintro ⟨p,nb⟩
          refine ⟨p, ?_⟩
          rintro ⟨a,b,ha,hab,hb,ca,cb,tri⟩
          exact nb ⟨a,b,ha,hab,hb,(ih a (by omega) ha).symm.trans ca,
            (ih b hb (by omega)).symm.trans cb,tri⟩
      have pf := (hf n hn).1 lat
      have pg := (hg n hn).1 lat
      exact le_antisymm (pf.2 ((congr _).mpr pg.1)) (pg.2 ((congr _).mp pf.1))
    · rw [(hf n hn).2 lat,(hg n hn).2 lat]

end LatticeBins
