import OrderThreshold

/-!
# Density transfer

The two inputs for density_one are stated separately. Complete character
correlations are estimated in the accompanying paper, and the small-order
prime count comes from the external order distribution theorem.
-/

noncomputable section
open Finset Filter ZMod
namespace OrderBridge

def PairInput : Prop := ∀ (p : ℕ) [Fact p.Prime], 31^4 ≤ p → WeilPairs p (window p)

def SmallFourthInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 43≤p → p<31^4 → p%4=1 → AllCosets p ((p-1)/4)

/-- The finite computation and the Weil input give coverage throughout
the index-four case. -/
theorem quartic_family (weil : PairInput) (finite : SmallFourthInput)
    {p : ℕ} [Fact p.Prime] (hp : 43≤p) (res : p%4=1)
    (ord : orderOf (16:ZMod p)=(p-1)/4) : Full p := by
  by_cases large : 31^4≤p
  · exact large_order large (weil p large) (Or.inr (by omega))
  · exact full_of_cosets hp (by rw [ord];exact finite p hp (by omega) res)

def below (X : ℕ) := (Finset.range (X+1)).filter Nat.Prime

open scoped Classical in
def exceptions (X : ℕ) := (below X).filter fun p => ¬Full p
open scoped Classical in
def covered (X : ℕ) := (below X).filter Full

def cutoff (p : ℕ) : ℝ := 2*((p:ℝ)^((↑(8:ℕ):ℝ)⁻¹))^7

def shortOrder (X : ℕ) := (below X).filter fun p =>
  (orderOf (16:ZMod p):ℝ) < cutoff p

def SparseOrderInput : Prop :=
  Tendsto (fun X : ℕ => ((shortOrder X).card:ℝ) / Nat.primeCounting X) atTop (nhds 0)

lemma below_card (X : ℕ) : (below X).card=Nat.primeCounting X := by
  rw [below,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]

theorem exceptions_bound (weil : PairInput) (X : ℕ) :
    (exceptions X).card ≤ 31^4 + (shortOrder X).card := by
  classical
  have sub : exceptions X ⊆ Finset.range (31^4) ∪ shortOrder X := by
    intro p h
    obtain ⟨hp,bad⟩ := mem_filter.mp h
    have : Fact p.Prime := ⟨(mem_filter.mp hp).2⟩
    by_cases sm : p<31^4
    · exact mem_union_left _ (mem_range.mpr sm)
    have large := le_of_not_gt sm
    exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge
      (fun h => bad (large_order large (weil p large) (Or.inl h)))⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans_eq (by rw [card_range]))

theorem exceptions_density_zero (weil : PairInput) (ord : SparseOrderInput) :
    Tendsto (fun X : ℕ => ((exceptions X).card:ℝ) / Nat.primeCounting X) atTop (nhds 0) := by
  have const : Tendsto (fun X : ℕ => (31:ℝ)^4 / Nat.primeCounting X) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((31:ℝ)^4)).comp Nat.tendsto_primeCounting
  have total := const.add ord
  rw [zero_add] at total
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) total
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exceptions_bound weil X) (by positivity)

/-- Conditional Lean transfer of the two external inputs to relative
density one for the full coverage property. -/
theorem density_one (weil : PairInput) (ord : SparseOrderInput) :
    Tendsto (fun X : ℕ => ((covered X).card:ℝ) / Nat.primeCounting X) atTop (nhds 1) := by
  classical
  have dose := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub (exceptions_density_zero weil ord)
  rw [sub_zero] at dose
  apply dose.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  have ne : (Nat.primeCounting X:ℝ)≠0 := by
    exact_mod_cast (Nat.primeCounting_eq_zero_iff.not.mpr (by omega : ¬ X≤1))
  have add : (covered X).card + (exceptions X).card = Nat.primeCounting X := by
    rw [←below_card]
    exact card_filter_add_card_filter_not (s:=below X) Full
  have eq : ((covered X).card:ℝ) + (exceptions X).card = Nat.primeCounting X := by
    exact_mod_cast add
  field_simp
  linarith

end OrderBridge
