import SparseDesigns
import DesignData

/-! A finite rigidity certificate with fifteen coordinates and two cores. -/
namespace Designs15
open SparseDesigns Finset
open scoped RealInnerProductSpace

abbrev V := Fin 15
def baseMask (t : Bool) (i : V) : ℕ := (if t then second else base)[i.val]?.getD 0
def bitSign (m : ℕ) (i : V) : ℤ := if m.testBit i.val then -1 else 1
def signZ (t : Bool) (r i : V) : ℤ := bitSign (baseMask t r) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem row_test : ∀ (t : Bool) (r : V), ∑ i, signZ t r i = -1 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem column_test : ∀ (t : Bool) (i j : V),
    ∑ r, signZ t r i * signZ t r j = (if i=j then 16 else 0) - 1 := by
  decide +kernel

def core (t : Bool) : Core V V where
  sign r i := (signZ t r i : ℝ)
  count := rfl
  binary := by
    intro r i
    unfold signZ bitSign
    split <;> norm_num
  balanced := by
    intro r
    exact_mod_cast row_test t r
  columns := by
    intro i j
    have e := column_test t i j
    rw [Fintype.card_fin]
    split <;> rename_i h <;> simp only [h, if_true, if_false] at e ⊢ <;> norm_cast

def pt (j : V) (n : ℕ) : V :=
  ⟨(((pathData[j.val]?.getD #[])[n]?.getD 0) % 15),by omega⟩

def choice (n : ℕ) : Bool := n % 2 = 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem path_cover : ∀ j x : V, x ≠ j → ∃ n : Fin 14, pt j n.val = x := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem path_active : ∀ (j : V) (n : Fin 13),
    pt j n.val ≠ j ∧ pt j (n.val + 1) ≠ j ∧
    ∀ r : V, signZ (choice n.val) r j = 1 →
      signZ (choice n.val) r (pt j n.val) =
        signZ (choice n.val) r (pt j (n.val+1)) := by
  decide +kernel

theorem link_step {j : V} {n : ℕ} (hn : n < 13) :
    Link core j (pt j n) (pt j (n+1)) := by
  obtain ⟨a,b,e⟩ := path_active j ⟨n,hn⟩
  refine ⟨a,b,choice n,?_⟩
  intro r h
  change (signZ (choice n) r j : ℝ) = 1 at h
  have h' : signZ (choice n) r j = 1 := by exact_mod_cast h
  exact congrArg Int.cast (e r h')

theorem connected : Connected core := by
  intro j x y hx hy
  have from0 (n : ℕ) (hn : n < 14) :
      Relation.ReflTransGen (Link core j) (pt j 0) (pt j n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (by omega)).tail (link_step (by omega))
  have back (n : ℕ) (hn : n < 14) :
      Relation.ReflTransGen (Link core j) (pt j n) (pt j 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      obtain ⟨a,b,t,h⟩ := link_step (j:=j) (n:=n) (by omega)
      exact .head ⟨b,a,t,fun r e => (h r e).symm⟩ (ih (by omega))
  obtain ⟨i,rfl⟩ := path_cover j x hx
  obtain ⟨l,rfl⟩ := path_cover j y hy
  exact (back _ i.isLt).trans (from0 _ l.isLt)

theorem lower_fourteen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module.Finite ℝ E] (p : V → E) (unit : ∀ i, ‖p i‖=1)
    (h : ∀ t, Meets (core t) p) : 14 ≤ Module.finrank ℝ E := by
  simpa using dimension_bound core connected (by simp) p unit h

end Designs15

#print axioms Designs15.lower_fourteen
