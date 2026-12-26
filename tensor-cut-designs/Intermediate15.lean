import Dimensions15
import IntermediateDesigns

/-!
# A third simple 2-(15,8,72) design, of least optimal dimension four

Five classes of three points each carry a regular simplex in dimension
four. The two matching systems connect all 90 cross-class unordered pairs.
The search data are reproduced by verify_intermediate.py. The checks below
use the Lean kernel directly.
-/

namespace Designs15.Intermediate
open SparseDesigns IntermediateDesigns Finset
open scoped RealInnerProductSpace

def masks : Array ℕ := #[17369, 24942, 8887, 11512, 28449, 19862, 3663, 31260, 14789, 7026, 22699, 22244, 5437, 14218, 29779]
def colors : Array (Fin 5) := #[0, 1, 4, 2, 3, 0, 0, 3, 4, 4, 2, 1, 3, 1, 2]
def reps : Array V := #[0, 1, 3, 4, 2]
def label (x : V) := colors[x.val]?.getD 0
def rep (a : Fin 5) := reps[a.val]?.getD 0

theorem section_test : ∀ a, label (rep a)=a := by decide +kernel

def mask (t : Bool) (r : V) : ℕ := (if t then masks else base)[r.val]?.getD 0
def sg (t : Bool) (r i : V) : ℤ := bitSign (mask t r) i

def initial : List ℕ := ([false,true] : List Bool).flatMap
  (fun t => (List.finRange 15).map (mask t))

def family := initial ++ initial.flatMap neighbors

def moved (t : Bool) (r j : V) := (32767 ^^^ mask t r) ||| (1 <<< j.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem parameters : IsDesign family := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem orthogonal_test : ∀ (t : Bool) (i j : V),
    ∑ r,sg t r i * sg t r j = (if i=j then 16 else 0) - 1 := by decide +kernel

set_option maxRecDepth 5000 in
theorem balance_test : ∀ (t : Bool) (r : V), ∑ i, sg t r i = -1 := by decide +kernel

def C (t : Bool) : Core V V where
  sign r i := (sg t r i : ℝ)
  count := rfl
  binary := by
    intro r i
    unfold sg bitSign
    split <;> norm_num
  balanced := by
    intro r
    exact_mod_cast balance_test t r
  columns := by
    intro i j
    have e := orthogonal_test t i j
    rw [Fintype.card_fin]
    split <;> rename_i h <;> simp only [h, if_true, if_false] at e ⊢ <;> norm_cast

def classZ (t : Bool) (r : V) (a : Fin 5) :=
  ∑ i ∈ univ.filter (fun i => label i=a), sg t r i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem value_test : ∀ (t : Bool) (r : V) (a : Fin 5),
    classZ t r a = -1 ∨ classZ t r a = 3 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem activity_test : ∀ (t : Bool) (r j : V), sg t r j = -1 →
    classZ t r (label j) = -1 := by decide +kernel

theorem pattern (t : Bool) : ClassPattern label 3 (C t) := by
  have cast (r : V) (a : Fin 5) :
      classSum label ((C t).sign r) a = (classZ t r a : ℝ) := by
    simp [classSum,classZ,C]
  constructor
  · decide
  · intro r a
    rw [cast]
    exact_mod_cast value_test t r a
  · intro r j e
    rw [cast]
    change (sg t r j : ℝ) = -1 at e
    exact_mod_cast activity_test t r j (by exact_mod_cast e)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem flip_test : ∀ (t : Bool) (r j : V), sg t r j = -1 →
    moved t r j ∈ family ∧ ∀ i : V, bitSign (moved t r j) i =
      -(sg t r i + if i=j then 2 else 0) := by decide +kernel

theorem initial_rows (m : ℕ) : m ∈ initial ↔ ∃ t r, m=mask t r := by
  constructor
  · intro h
    obtain ⟨t,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨r,_,eq⟩ := List.mem_map.mp e
    exact ⟨t,r,eq.symm⟩
  · rintro ⟨t,r,rfl⟩
    exact List.mem_flatMap.mpr ⟨t,by cases t <;> simp,
      List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩⟩

theorem contains (t : Bool) (r : V) : mask t r ∈ family :=
  List.mem_append.mpr (Or.inl ((initial_rows _).mpr ⟨t,r,rfl⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem neg_row (p : V → E) {t : Bool} {r j : V} (e : sg t r j = -1) :
    vec (row (moved t r j)) p = -vec (SparseDesigns.flip ((C t).sign r) j) p := by
  unfold vec
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_smul]
  congr 1
  dsimp [row,SparseDesigns.flip,C]
  rw [(flip_test t r j e).2]
  split <;> norm_num

theorem fits (p : V → E) :
    AtCeiling family p ↔ (∀ i, ‖p i‖=1) ∧ ∀ t, Meets (C t) p := by
  constructor
  · rintro ⟨unit,h⟩
    refine ⟨unit,fun t => ?_⟩
    constructor
    · intro r
      norm_num
      exact h _ (contains t r)
    · intro r j e
      change (sg t r j : ℝ) = -1 at e
      have z : sg t r j = -1 := by exact_mod_cast e
      have a := h _ (flip_test t r j z).1
      rw [neg_row p z,norm_neg] at a
      norm_num only [Fintype.card_fin,Nat.cast_ofNat,show (15:ℝ)+1 = 16 by norm_num]
      exact a
  · rintro ⟨unit,h⟩
    refine ⟨unit,?_⟩
    intro m hm
    rcases List.mem_append.mp hm with old|new
    · obtain ⟨t,r,rfl⟩ := (initial_rows m).mp old
      have a := (h t).base r
      norm_num at a
      exact a
    · obtain ⟨b,hb,hnew⟩ := List.mem_flatMap.mp new
      obtain ⟨t,r,rfl⟩ := (initial_rows b).mp hb
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp hnew
      have bit := (List.mem_filter.mp mj).2
      have z : sg t r j = -1 := by simp [sg,bitSign,bit]
      have a := (h t).swap r j (by change (sg t r j:ℝ) = -1; exact_mod_cast z)
      norm_num at a
      rw [show (32767 ^^^ mask t r) ||| (1 <<< j.val) = moved t r j by rfl,
        neg_row p z,norm_neg]
      exact a

/-- Each entry after the first lists a cross-class pair, an earlier
entry, their common endpoint and the core certifying that step. -/
def tree : Array (V × V × ℕ × V × Bool) := #[
  (0,1,0,0,false),
  (0,2,0,0,false),
  (1,2,0,1,false),
  (0,8,0,0,true),
  (1,8,0,1,true),
  (0,14,1,0,true),
  (2,14,1,2,true),
  (1,12,2,1,true),
  (2,12,2,2,true),
  (0,7,3,0,false),
  (7,8,3,8,false),
  (1,10,4,1,false),
  (8,10,4,8,false),
  (0,13,5,0,false),
  (13,14,5,14,false),
  (2,11,6,2,false),
  (11,14,6,14,false),
  (1,14,7,1,false),
  (12,14,7,12,false),
  (2,13,8,2,false),
  (12,13,8,12,false),
  (0,10,9,0,true),
  (7,10,9,7,true),
  (5,7,10,7,true),
  (5,8,10,8,true),
  (1,5,11,1,true),
  (5,10,11,10,true),
  (6,8,12,8,true),
  (6,10,12,10,true),
  (0,3,13,0,true),
  (3,13,13,13,true),
  (7,13,14,13,true),
  (7,14,14,14,true),
  (2,5,15,2,true),
  (5,11,15,11,true),
  (6,11,16,11,true),
  (6,14,16,14,true),
  (1,9,17,1,true),
  (9,14,17,14,true),
  (8,12,18,12,true),
  (8,14,18,14,true),
  (2,10,19,2,true),
  (10,13,19,13,true),
  (5,12,20,12,true),
  (5,13,20,13,true),
  (0,9,21,0,false),
  (9,10,21,10,false),
  (2,7,22,7,false),
  (5,14,24,5,false),
  (1,3,25,1,false),
  (3,5,25,5,false),
  (10,12,26,10,false),
  (6,13,27,6,false),
  (8,13,27,8,false),
  (10,11,28,10,false),
  (0,4,29,0,false),
  (3,4,29,3,false),
  (3,9,30,3,false),
  (9,13,30,13,false),
  (6,7,32,7,false),
  (2,4,33,2,false),
  (4,5,33,5,false),
  (5,9,34,5,false),
  (9,11,34,11,false),
  (1,7,37,1,false),
  (7,9,37,9,false),
  (4,9,38,9,false),
  (4,14,38,14,false),
  (3,8,39,8,false),
  (3,12,39,12,false),
  (4,10,42,10,false),
  (4,13,42,13,false),
  (0,12,45,0,true),
  (9,12,45,9,true),
  (2,3,47,2,true),
  (3,7,47,7,true),
  (1,4,49,1,true),
  (11,12,51,12,true),
  (6,9,52,6,true),
  (4,8,53,8,true),
  (0,11,55,0,true),
  (4,11,55,4,true),
  (1,6,59,6,true),
  (2,6,60,2,true),
  (4,6,60,4,true),
  (7,11,63,11,true),
  (3,11,68,3,true),
  (8,11,68,8,true),
  (3,6,69,3,true),
  (6,12,69,12,true)]

def entry (i : ℕ) := tree[i]?.getD (0,1,0,0,false)
def a (i : ℕ) := (entry i).1
def b (i : ℕ) := (entry i).2.1
def parent (i : ℕ) := (entry i).2.2.1
def pivot (i : ℕ) := (entry i).2.2.2.1
def which (i : ℕ) := (entry i).2.2.2.2
def other (i : ℕ) (j : V) := if a i=j then b i else a i

set_option maxRecDepth 7000 in
set_option maxHeartbeats 16000000 in
theorem tree_edges : ∀ n : Fin 89,
    let i := n.val+1
    let k := parent i
    let j := pivot i
    k < i ∧ (a i=j ∨ b i=j) ∧ (a k=j ∨ b k=j) ∧
    other i j ≠ j ∧ other k j ≠ j ∧
    ∀ r : V, sg (which i) r j = 1 →
      sg (which i) r (other i j) = sg (which i) r (other k j) := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem cover : ∀ (c : Fin 5) (x : V), label x ≠ c →
    ∃ n : Fin 90, (a n.val=x ∧ b n.val=rep c) ∨ (a n.val=rep c ∧ b n.val=x) := by
  decide +kernel

private theorem rotate (p : V → E) (i : ℕ) (j : V) (e : a i=j ∨ b i=j) :
    ⟪p (a i),p (b i)⟫ = ⟪p (other i j),p j⟫ := by
  unfold other
  by_cases h : a i=j
  · rw [if_pos h,h,real_inner_comm]
  · rw [if_neg h,e.resolve_left h]

theorem transport (p : V → E) (unit : ∀ i, ‖p i‖=1) (hit : ∀ t, Meets (C t) p)
    (i : ℕ) (hi : i < 90) : ⟪p (a i),p (b i)⟫ = ⟪p (a 0),p (b 0)⟫ := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rfl
    | succ n =>
      have edge := tree_edges ⟨n,by omega⟩
      dsimp only at edge
      obtain ⟨lt,u,v,n1,n2,rule⟩ := edge
      apply Eq.trans _ (ih _ lt (by omega))
      rw [rotate p _ _ u,rotate p _ _ v]
      apply propagate _ p unit (hit (which (n+1))) n1 n2
      intro r h
      change (sg (which (n+1)) r (pivot (n+1)) : ℝ) = 1 at h
      exact congrArg Int.cast (rule r (by exact_mod_cast h))

theorem lower [Module.Finite ℝ E] (p : V → E) (goal : AtCeiling family p) :
    4 ≤ Module.finrank ℝ E := by
  obtain ⟨unit,hit⟩ := (fits p).mp goal
  have center := (saturate (C false) p unit (hit false).base).1
  have outside (c : Fin 5) (x : V) (ne : label x ≠ c) :
      ⟪p x,p (rep c)⟫ = ⟪p (a 0),p (b 0)⟫ := by
    obtain ⟨n,h⟩ := cover c x ne
    have e := transport p unit hit n.val n.isLt
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · rwa [hx,hy] at e
    · rw [hx,hy,real_inner_comm] at e
      exact e
  exact representative_bound (by decide) section_test unit center outside

theorem minimum : IsLeast (feasibleDimensions family) 4 := by
  obtain ⟨p,unit,hit⟩ := class_upper (by decide) pattern
  refine ⟨⟨_,inferInstance,inferInstance,inferInstance,?_,p,(fits p).mpr ⟨unit,hit⟩⟩,?_⟩
  · simp
  · rintro d ⟨F,i,j,k,rfl,q,h⟩
    exact lower q h

theorem upper (p : V → E) (unit : ∀ i, ‖p i‖=1) :
    ∃ m ∈ family, ‖vec (row m) p‖^2 ≤ 16 :=
  upper_score family (contains false) p unit

theorem three_designs :
    IsDesign small ∧ IsDesign family ∧ IsDesign large ∧
    IsLeast (feasibleDimensions small) 2 ∧
    IsLeast (feasibleDimensions family) 4 ∧
    IsLeast (feasibleDimensions large) 14 :=
  ⟨small_parameters,parameters,large_parameters,small_minimum,minimum,large_minimum⟩

end Designs15.Intermediate

#print axioms Designs15.Intermediate.upper
#print axioms Designs15.Intermediate.three_designs
