import WeightedGap
import WeightedWitnesses

/-!
# The exact spectrum of least optimal dimensions

Nonnegative weights multiply squared norms on complete Johnson layers.
All realizable minimum dimensions already occur with at most three
layers, using strictly positive weights.
-/

noncomputable section
namespace JohnsonMix.Weighted
open Finset
variable {L D : ℕ}

/-- Some nonempty valid instance has least optimal dimension D. -/
def Occurs (L D : ℕ) : Prop :=
  ∃ (F : Finset ℕ) (w : ℕ → ℝ) (z : ℝ),
    F.Nonempty ∧ Valid L F ∧ (∀ s∈F, 0 ≤ w s) ∧
    IsGreatest (guarantees L F w) z ∧ IsLeast (attainable L F w z) D

/-- At most three positively weighted layers suffice. -/
def ShortWitness (L D : ℕ) : Prop :=
  ∃ (F : Finset ℕ) (w : ℕ → ℝ) (z : ℝ),
    F.Nonempty ∧ F.card ≤ 3 ∧ Valid L F ∧ (∀ s∈F, 0 < w s) ∧
    IsGreatest (guarantees L F w) z ∧ IsLeast (attainable L F w z) D

/-- A parity-sensitive list covering the small cases as well. -/
def Allowed (L D : ℕ) : Prop :=
  D = 1 ∨ D = L-1 ∨ D = L ∨
    (Even L ∧ (D = 2 ∨ (L/2+2 ≤ D ∧ D ≤ L)))

theorem short_occurs (h : ShortWitness L D) : Occurs L D := by
  obtain ⟨F,w,z,hF,_,valid,weights,best,least⟩ := h
  exact ⟨F,w,z,hF,valid,fun i hi => (weights i hi).le,best,least⟩

theorem only_allowed (hL : 2 ≤ L) (h : Occurs L D) : Allowed L D := by
  obtain ⟨F,w,z,hF,valid,weights,best,least⟩ := h
  have eq := best.unique (weighted_maximum hL valid hF w)
  rw [eq] at least
  obtain ⟨lo,hi⟩ := range_bounds hL valid hF least
  unfold Allowed
  rcases Nat.even_or_odd L with even|odd
  · have ev := even
    obtain ⟨m,hm⟩ := ev
    have id : L = 2*m := by omega
    by_cases large : 3 ≤ m
    · clear hm
      subst L
      have t := even_gap large valid hF weights least
      rw [and_iff_right even]
      omega
    · rw [and_iff_right even]
      omega
  · have t := odd_gap (by obtain ⟨k,hk⟩ := odd; omega) odd valid hF weights least
    tauto

private theorem head_positive (hL : 2 ≤ L) : 0 < delta L 0 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  norm_num [delta]
  nlinarith

private theorem middle_negative (hL : 2 ≤ L) : delta L (L/2) < 0 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have a : (L:ℝ) - 2*((L/2:ℕ):ℝ) = 0 ∨ (L:ℝ) - 2*((L/2:ℕ):ℝ) = 1 := by
    rcases (show L = 2*(L/2) ∨ L = 2*(L/2)+1 by omega) with a|a
    · left
      rw [sub_eq_zero]
      exact_mod_cast a
    · right
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show L = 1+2*(L/2) by omega)
  unfold delta
  rcases a with a|a <;> rw [a] <;> linarith

theorem unweighted_witness (hL : 2 ≤ L) (h : D = 1 ∨ D = L-1 ∨ D = L) :
    ShortWitness L D := by
  classical
  have pos := head_positive hL
  have neg := middle_negative hL
  rcases h with e|e|e <;> subst D
  · have t := single_layer hL (Nat.zero_le L)
    dsimp only at t
    simp only [if_neg (not_lt.mpr pos.le)] at t
    exact ⟨{0},fun _ => 1,_,by simp,by simp,by simp [Valid],by simp,t⟩
  · have t := single_layer hL (Nat.div_le_self L 2)
    dsimp only at t
    simp only [if_pos neg] at t
    exact ⟨{L/2},fun _ => 1,_,by simp,by simp,
      by simp [Valid,Nat.div_le_self L 2],by simp,t⟩
  · let F : Finset ℕ := {0,1,L/2}
    have good : Valid L F := by
      intro i hi
      simp [F] at hi
      omega
    have ne : F.Nonempty := ⟨0,by simp [F]⟩
    have sz : F.card ≤ 3 := by
      have a := card_insert_le (0:ℕ) ({1,L/2} : Finset ℕ)
      have b := card_insert_le (1:ℕ) ({L/2} : Finset ℕ)
      simp only [card_singleton] at b
      unfold F
      omega
    have test : Detects L F := by
      by_cases small : L ≤ 3
      · exact Or.inl small
      · exact Or.inr ⟨1, by simp [F], by omega, by omega, by omega⟩
    have hn : ∃ i∈F, delta L i < 0 := ⟨L/2,by simp [F],neg⟩
    have hp : ∃ i∈F, 0 < delta L i := ⟨0,by simp [F],pos⟩
    have t := all_dimensions hL good ne
    rw [minimumDimension, if_pos hn, if_pos hp, strictDimension, if_pos test] at t
    exact ⟨F,fun _ => 1,_,ne,sz,good,by simp,unweighted_maximum hL good ne,t⟩

theorem short_witness (hL : 2 ≤ L) (h : Allowed L D) : ShortWitness L D := by
  by_cases basic : D = 1 ∨ D = L-1 ∨ D = L
  · exact unweighted_witness hL basic
  unfold Allowed at h
  have hh : Even L ∧ (D = 2 ∨ (L/2+2 ≤ D ∧ D ≤ L)) := by tauto
  obtain ⟨ev,more⟩ := hh
  obtain ⟨m,hm⟩ := ev
  have e : L = 2*m := by omega
  have large : 2 ≤ m := by omega
  rw [e]
  rcases more with rfl|⟨lo,hi⟩
  · obtain ⟨v,w,g,l⟩ := witness_two large
    have sz := card_insert_le (0:ℕ) ({m} : Finset ℕ)
    rw [card_singleton] at sz
    exact ⟨{0,m},pairWeights m,2,by simp,by omega,v,w,g,l⟩
  · obtain ⟨v,w,g,l⟩ := witness_high (d:=D) large (by omega) (by omega)
    have sz : (layers m D).card ≤ 3 := by
      have a := card_insert_le (0:ℕ) ({m,probe m D} : Finset ℕ)
      have b := card_insert_le m ({probe m D} : Finset ℕ)
      rw [card_singleton] at b
      unfold layers
      omega
    exact ⟨layers m D,forces m D,4,by simp [layers],sz,v,w,g,l⟩

theorem dimension_spectrum (hL : 2 ≤ L) : Occurs L D ↔ Allowed L D :=
  ⟨only_allowed hL,fun h => short_occurs (short_witness hL h)⟩

theorem three_layers_suffice (hL : 2 ≤ L) : Occurs L D ↔ ShortWitness L D :=
  ⟨fun h => short_witness hL (only_allowed hL h),short_occurs⟩

end JohnsonMix.Weighted
end

#print axioms JohnsonMix.Weighted.dimension_spectrum
#print axioms JohnsonMix.Weighted.three_layers_suffice
