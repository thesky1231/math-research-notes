import LatticeColoring.DyadicCycle

/-! A finite counting estimate for an axis-parallel square at any position.
The error term bounds the number of centers on a fixed finite family of
exceptional lines. No assumption about the distribution of the bins is used. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518
noncomputable section

def box (a b : ℤ) (r : ℕ) : Finset Point :=
  Finset.Ico (a-r) (a+r) ×ˢ Finset.Ico (b-r) (b+r)

def evenPart (T : Finset Point) := T.filter fun p => (p.1+p.2)%2=0
def oddPart (T : Finset Point) := T.filter fun p => (p.1+p.2)%2=1

private theorem width (a : ℤ) (r : ℕ) :
    (Finset.Ico (a-r) (a+r)).card = 2*r := by
  rw [Int.card_Ico]
  omega

theorem box_parities (a b : ℤ) (r : ℕ) :
    (evenPart (box a b r)).card = 2*r^2 ∧ (oddPart (box a b r)).card = 2*r^2 := by
  have same : (evenPart (box a b r)).card = (oddPart (box a b r)).card := by
    apply Finset.card_bij (fun p _ => (2*a-1-p.1,p.2))
    · rintro ⟨x,y⟩ hp
      simp only [evenPart,oddPart,box,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hp ⊢
      omega
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
      simp at e ⊢
      omega
    · rintro ⟨x,y⟩ hp
      refine ⟨(2*a-1-x,y), ?_, ?_⟩
      · simp only [evenPart,oddPart,box,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hp ⊢
        omega
      · simp
  have complement : oddPart (box a b r) =
      (box a b r).filter (fun p => ¬ (p.1+p.2)%2=0) := by
    ext p
    simp [oddPart]
  have total : (evenPart (box a b r)).card + (oddPart (box a b r)).card =
      (box a b r).card := by
    rw [complement]
    exact Finset.card_filter_add_card_filter_not _
  have size : (box a b r).card = 4*r^2 := by
    rw [box,Finset.card_product,width,width]
    ring
  omega

private abbrev Line := ℤ × ℤ × ℤ

private def codes : Finset Line :=
  Finset.Icc (-12) 12 ×ˢ Finset.Icc (-12) 12 ×ˢ Finset.Icc (-72) 72

private def lineIn (T : Finset Point) (L : Line) :=
  T.filter fun p => (L.1 ≠ 0 ∨ L.2.1 ≠ 0) ∧ p.1*L.1 + p.2*L.2.1 = L.2.2

private theorem line_bound (a b : ℤ) (r : ℕ) (L : Line) :
    (lineIn (box a b r) L).card ≤ 2*r := by
  by_cases hz : L.1 ≠ 0
  · rw [← width b]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq eq
      have e := (Finset.mem_filter.mp hp).2.2
      have d := (Finset.mem_filter.mp hq).2.2
      rw [eq] at e
      exact Prod.ext (mul_right_cancel₀ hz (by linarith)) eq
  · rw [← width a]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq eq
      have e := (Finset.mem_filter.mp hp).2.2
      have d := (Finset.mem_filter.mp hq).2.2
      have hy := (Finset.mem_filter.mp hp).2.1.resolve_left hz
      rw [eq] at e
      exact Prod.ext eq (mul_right_cancel₀ hy (by linarith))

private def bad (a b : ℤ) (r : ℕ) :=
  codes.biUnion (lineIn (box a b r))

private def core (a b : ℤ) (r : ℕ) :=
  evenPart (box a b r) \ bad a b r

private theorem core_bound (a b : ℤ) (r : ℕ) :
    2*r^2-181250*r ≤ (core a b r).card := by
  have n : codes.card = 90625 := by
    simp only [codes,Finset.card_product,Int.card_Icc]
    decide
  have h : (bad a b r).card ≤ 181250*r := by
    apply le_trans Finset.card_biUnion_le
    apply le_trans (Finset.sum_le_sum (s:=codes) (fun L _ => line_bound a b r L))
    rw [Finset.sum_const,n,smul_eq_mul]
    exact le_of_eq (by ring)
  have sub : (evenPart (box a b r)).card ≤ (core a b r).card + (bad a b r).card :=
    Finset.card_le_card_sdiff_add_card
  rw [(box_parities a b r).1] at sub
  omega

private theorem core_regular {a b : ℤ} {r : ℕ} {p : Point} (mem : p ∈ core a b r) :
    Regular p.1 p.2 := by
  obtain ⟨even,good⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨inside,par⟩ := Finset.mem_filter.mp even
  refine ⟨par,?_⟩
  intro u v lu hu lv hv nz range
  apply good
  refine Finset.mem_biUnion.mpr ⟨(u,v,p.1*u+p.2*v),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨lu,hu⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨lv,hv⟩,Finset.mem_Icc.mpr range⟩⟩
  · exact Finset.mem_filter.mpr ⟨inside,nz,rfl⟩

/-- This counts vectors, preserving the multiplicity of equal squared lengths. -/
def population (f : ℕ → ℕ) (s k : ℕ) (T : Finset Point) :=
  ((oddPart T).filter fun p => f (s * norm p) = k).card

private theorem slide_bound (f : ℕ → ℕ) (s k : ℕ) (a b : ℤ) (r : ℕ)
    {p : Point} (hp : Small p) :
    (∑ v ∈ core a b r, mark k (col f s v.1 v.2 p)) ≤
      population f s k (box a b (r+6)) := by
  unfold mark
  rw [Finset.sum_boole, Nat.cast_id]
  apply Finset.card_le_card_of_injOn (fun v : Point => (v.1-p.1,v.2-p.2))
  · intro v mem
    obtain ⟨mv,hit⟩ := Finset.mem_filter.mp mem
    obtain ⟨inside,par⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp mv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,hit⟩
    · simp only [box,Finset.mem_product,Finset.mem_Ico] at inside ⊢
      unfold Small at hp
      omega
    · have := hp.2.2.2.2
      dsimp
      omega
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    simpa using e

theorem translated_bound {ι : Type} [Fintype ι]
    (f : ℕ → ℕ) (s k h : ℕ) (P : ι → Point) (small : ∀ i, Small (P i))
    (window : ∀ x y, Regular x y → h ≤ ∑ i, mark k (col f s x y (P i)))
    (a b : ℤ) (r : ℕ) :
    h * (2*r^2-181250*r) ≤
      Fintype.card ι * population f s k (box a b (r+6)) := by
  calc
    _ ≤ h * (core a b r).card := Nat.mul_le_mul_left h (core_bound a b r)
    _ = ∑ _ ∈ core a b r, h := by simp [mul_comm]
    _ ≤ ∑ v ∈ core a b r, ∑ i, mark k (col f s v.1 v.2 (P i)) :=
      Finset.sum_le_sum (fun v hv => window _ _ (core_regular hv))
    _ = ∑ i, ∑ v ∈ core a b r, mark k (col f s v.1 v.2 (P i)) := Finset.sum_comm
    _ ≤ ∑ _ : ι, population f s k (box a b (r+6)) :=
      Finset.sum_le_sum (fun i _ => slide_bound f s k a b r (small i))
    _ = _ := by simp

/-- All three finite box estimates, with arbitrary center. Dividing by
2(r+6)^2 gives lower proportions tending to 3/5, 11/20 and 2/5. -/
theorem three_box_bounds {f : ℕ → ℕ} (g : greedy f) (a b : ℤ) (r : ℕ) :
    let N := 2*r^2-181250*r
    let B := box a b (r+6)
    3*N ≤ 5*population f 1 3 B ∧
    11*N ≤ 20*population f 2 4 B ∧
    2*N ≤ 5*population f 4 5 B := by
  have third := translated_bound f 1 3 15
    (fun i : Fin 5 × Fin 5 => plus (crossA i.1) (crossB i.2)) (by decide +kernel)
    (fun x y R => by rw [Fintype.sum_prod_type]; exact third_window g R) a b r
  have fourth := translated_bound f 2 4 11
    (fun i : Fin 5 × Fin 4 => plus (crossA i.1) (squareB i.2)) (by decide +kernel)
    (fun x y R => by rw [Fintype.sum_prod_type]; exact fourth_window g R) a b r
  have fifth := translated_bound f 4 5 4
    (Sum.elim crossA interlace)
    (by rintro (i|i)
        · exact (show ∀ j, Small (crossA j) by decide +kernel) i
        · exact (show ∀ j, Small (interlace j) by decide +kernel) i)
    (fun x y R => by rw [Fintype.sum_sum_type]; exact fifth_window g R) a b r
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at third fourth fifth
  dsimp
  omega

end
end HamiltonBins.Dyadic

#print axioms HamiltonBins.Dyadic.three_box_bounds
