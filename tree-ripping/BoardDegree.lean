import Mathlib

/-! The highest nonzero coefficient of the hit polynomial of disjoint rectangles. -/

namespace TreeRipping.Board
open Finset Polynomial

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

abbrev Fiber (f : P→V) (i : V) := {x : P // f x=i}
abbrev Good (f g : P→V) (π : Equiv.Perm P) (i : V) := {x : P // f x=i ∧ g (π x)=i}

def hits (f g : P→V) (π : Equiv.Perm P) : ℕ :=
  ∑ i, Fintype.card (Good f g π i)

def capacity (f g : P→V) : ℕ :=
  ∑ i, min (Fintype.card (Fiber f i)) (Fintype.card (Fiber g i))

omit [DecidableEq P] in
theorem hits_le (f g : P→V) (π : Equiv.Perm P) : hits f g π ≤ capacity f g := by
  apply sum_le_sum
  intro i _
  apply le_min
  · exact Fintype.card_le_of_injective (fun x : Good f g π i => (⟨x.val,x.property.1⟩ : Fiber f i))
      (fun _ _ h => Subtype.ext (congrArg (fun x : Fiber f i => x.val) h))
  · exact Fintype.card_le_of_injective (fun x : Good f g π i => (⟨π x.val,x.property.2⟩ : Fiber g i))
      (fun _ _ h => Subtype.ext (π.injective (congrArg Subtype.val h)))

private noncomputable def pick (f : P→V) (k : V→ℕ)
    (h : ∀ i, k i ≤ Fintype.card (Fiber f i)) (v : Σ i, Fin (k i)) : P :=
  ((Fintype.equivFin (Fiber f v.1)).symm (Fin.castLE (h _) v.2)).val

omit [Fintype V] [DecidableEq P] in
private theorem pick_fiber (f : P→V) (k : V→ℕ)
    (h : ∀ i, k i ≤ Fintype.card (Fiber f i)) (v : Σ i, Fin (k i)) :
    f (pick f k h v) = v.1 :=
  ((Fintype.equivFin (Fiber f v.1)).symm (Fin.castLE (h _) v.2)).property

omit [Fintype V] [DecidableEq P] in
private theorem pick_injective (f : P→V) (k : V→ℕ)
    (h : ∀ i, k i ≤ Fintype.card (Fiber f i)) : Function.Injective (pick f k h) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have ij : i=j := (pick_fiber f k h ⟨i,x⟩).symm.trans ((congrArg f he).trans (pick_fiber f k h ⟨j,y⟩))
  subst j
  have eq : (Fintype.equivFin (Fiber f i)).symm (Fin.castLE (h _) x) =
      (Fintype.equivFin (Fiber f i)).symm (Fin.castLE (h _) y) := Subtype.ext he
  have xy : x=y := Fin.ext (congrArg (fun j : Fin (Fintype.card (Fiber f i)) => j.val) ((Fintype.equivFin (Fiber f i)).symm.injective eq))
  rw [xy]

omit [DecidableEq P] in
/-- Every rectangular block can be saturated on its smaller side simultaneously.
The union of the chosen injections extends to a single permutation. -/
theorem exists_saturated (f g : P→V) : ∃ π : Equiv.Perm P, hits f g π=capacity f g := by
  classical
  let k := fun i => min (Fintype.card (Fiber f i)) (Fintype.card (Fiber g i))
  have hf (i : V) : k i≤Fintype.card (Fiber f i) := min_le_left ..
  have hg (i : V) : k i≤Fintype.card (Fiber g i) := min_le_right ..
  obtain ⟨π,ext⟩ := Equiv.Perm.exists_extending_pair (pick f k hf) (pick g k hg)
    (pick_injective f k hf) (pick_injective g k hg)
  refine ⟨π,le_antisymm (hits_le f g π) ?_⟩
  apply sum_le_sum
  intro i _
  let embed (j : Fin (k i)) : Good f g π i :=
    ⟨pick f k hf ⟨i,j⟩,pick_fiber f k hf ⟨i,j⟩,by rw [ext]; exact pick_fiber g k hg ⟨i,j⟩⟩
  have inj : Function.Injective embed := by
    intro x y h
    have he : (⟨i,x⟩ : Σ i, Fin (k i))=⟨i,y⟩ := pick_injective f k hf (congrArg (fun v : Good f g π i => v.val) h)
    simpa using he
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective embed inj

noncomputable def weight (f g : P→V) : ℕ[X] :=
  ∑ π : Equiv.Perm P, X^(hits f g π)

/-- The top degree of the full permutation hit polynomial equals the sum
of the smaller rectangle dimensions. -/
theorem weight_natDegree (f g : P→V) : (weight f g).natDegree=capacity f g := by
  obtain ⟨π,hπ⟩ := exists_saturated f g
  have coeff : (weight f g).coeff (capacity f g) ≠ 0 := by
    simp only [weight,finsetSum_coeff,coeff_X_pow]
    apply Nat.ne_of_gt
    apply sum_pos'
    · intros; positivity
    · exact ⟨π,mem_univ _,by simp [hπ]⟩
  apply le_antisymm _ (le_natDegree_of_ne_zero coeff)
  apply natDegree_sum_le_of_forall_le
  intro σ _
  simpa using hits_le f g σ

end TreeRipping.Board
#print axioms TreeRipping.Board.weight_natDegree
