import SparseDesigns
import JohnsonRigidity

/-!
# An intermediate optimal dimension from a partition of the points

An enlarged sign core is certified by its base rows and its one-coordinate
flips. A class-simplex configuration is optimal when each class sum in
each base row is either the class size or −1, with −1 on every class
containing a negative entry. Connectivity only needs to hold off the
class of one representative per class.
-/

noncomputable section
namespace IntermediateDesigns
open SparseDesigns Finset
open scoped RealInnerProductSpace

variable {ι R T E : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : ℕ} {label : ι → Fin H} {rep : Fin H → ι}
variable {p : ι → E}

omit [DecidableEq ι] in
/-- Only the entries in the rows of the representatives are needed. -/
theorem representative_bound [Module.Finite ℝ E] (hH : 2 ≤ H)
    (right : ∀ a, label (rep a)=a) (unit : ∀ i, ‖p i‖=1) (center : ∑ i,p i=0)
    {b : ℝ} (outside : ∀ a x, label x ≠ a → ⟪p x,p (rep a)⟫ = b) :
    H-1 ≤ Module.finrank ℝ E := by
  let r : Fin H := ⟨0,by omega⟩
  let t : Fin H := ⟨1,by omega⟩
  have rt : r ≠ t := by simp [r,t]
  have off (x j : Fin H) (ne : x ≠ j) : ⟪p (rep x),p (rep j)⟫=b :=
    outside j _ (by rwa [right])
  have proper : b ≠ 1 := by
    intro e
    have equal (a : Fin H) (x : ι) (ne : label x ≠ a) : p x = p (rep a) := by
      have z : ‖p x - p (rep a)‖^2=0 := by
        rw [norm_sub_sq_real,unit,unit,outside a x ne,e]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    have all (x : ι) : p x = p (rep r) := by
      by_cases h : label x=r
      · exact (equal t x (by rwa [h])).trans (equal t (rep r) (by rwa [right])).symm
      · exact equal r x h
    have total : (Fintype.card ι:ℝ) • p (rep r) = 0 := by
      calc
        _ = ∑ _ : ι,p (rep r) := by simp [Nat.cast_smul_eq_nsmul]
        _ = ∑ i,p i := Finset.sum_congr rfl (fun i _ => (all i).symm)
        _ = 0 := center
    have positive : (0:ℝ)< Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨rep r⟩)
    have nz := (smul_eq_zero.mp total).resolve_left positive.ne'
    have eq := unit (rep r)
    rw [nz,norm_zero] at eq
    norm_num at eq
  have li := SparseDesigns.simplex_independent (p:=fun a => p (rep a))
    (fun _ => unit _) proper off r
  simpa [Ne,Fintype.card_subtype_compl] using li.fintype_card_le_finrank

def ExternalConnected (label : ι → Fin H) (rep : Fin H → ι) (cores : T → Core ι R) : Prop :=
  ∀ a x y, label x ≠ a → label y ≠ a →
    Relation.ReflTransGen (Link cores (rep a)) x y

/-- Connected matching unions on the external points of H representatives
give the dimension lower bound H−1. -/
theorem external_bound [Module.Finite ℝ E] [Nonempty T] (hH : 2 ≤ H)
    (right : ∀ a, label (rep a)=a) {cores : T → Core ι R}
    (conn : ExternalConnected label rep cores)
    (unit : ∀ i, ‖p i‖=1) (hit : ∀ t, Meets (cores t) p) :
    H-1 ≤ Module.finrank ℝ E := by
  have same (a : Fin H) (x y : ι) (hx : label x ≠ a) (hy : label y ≠ a) :
      ⟪p x,p (rep a)⟫=⟪p y,p (rep a)⟫ := by
    have path := conn a x y hx hy
    clear hx hy
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨j,k,t,eq⟩ := edge
      exact ih.trans (propagate _ p unit (hit t) j k eq)
  obtain ⟨u⟩ := ‹Nonempty T›
  have center := (saturate _ p unit (hit u).base).1
  let r : Fin H := ⟨0,by omega⟩
  let t : Fin H := ⟨1,by omega⟩
  have rt : t ≠ r := by simp [t,r]
  apply representative_bound hH right unit center (b:=⟪p (rep t),p (rep r)⟫)
  intro a x hx
  by_cases h : a=r
  · subst a; exact same r x _ hx (by rwa [right])
  · rw [same a x (rep r) hx (by rw [right]; exact Ne.symm h),
       real_inner_comm (p (rep a)) (p (rep r))]
    exact same r _ _ (by rwa [right]) (by rwa [right])

def classSum (label : ι → Fin H) (w : ι → ℝ) (r : Fin H) :=
  ∑ i ∈ univ.filter (fun i => label i=r),w i

omit [DecidableEq ι] in
theorem simplex_projection (hH : 2 ≤ H) {q : Fin H → E}
    (shape : JohnsonMix.Shape q (JohnsonMix.lower H)) (label : ι → Fin H)
    (w : ι → ℝ) (r : Fin H) :
    ((H:ℝ)-1)*⟪vec w (fun i => q (label i)),q r⟫ =
      (H:ℝ)*classSum label w r - ∑ i,w i := by
  have hl : (2:ℝ) ≤ H := by exact_mod_cast hH
  have pair (a : Fin H) :
      ((H:ℝ)-1)*⟪q a,q r⟫ = (if a=r then (H:ℝ) else 0) - 1 := by
    rw [shape]
    by_cases h : a=r
    · rw [if_pos h,if_pos h,mul_one]
    · rw [if_neg h,if_neg h,JohnsonMix.lower,mul_div_cancel₀ _ (by linarith)]
      ring
  unfold vec classSum
  rw [sum_inner,Finset.mul_sum,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,mul_left_comm,pair]
  split <;> ring

omit [DecidableEq ι] in
theorem simplex_score (hH : 2 ≤ H) {q : Fin H → E}
    (shape : JohnsonMix.Shape q (JohnsonMix.lower H))
    (label : ι → Fin H) (w : ι → ℝ) :
    ((H:ℝ)-1)*‖vec w (fun i => q (label i))‖^2 =
      (H:ℝ)*(∑ r,(classSum label w r)^2) - (∑ i,w i)^2 := by
  let V := vec w (fun i => q (label i))
  have split : ((H:ℝ)-1)*⟪V,V⟫ =
      ∑ i, w i * (((H:ℝ)-1)*⟪V,q (label i)⟫) := by
    conv_lhs => rhs; rhs; unfold V vec
    rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_right,mul_left_comm]
  rw [← real_inner_self_eq_norm_sq,split]
  have term (i : ι) :
      w i * (((H:ℝ)-1)*⟪V,q (label i)⟫) =
       (H:ℝ)*(w i * classSum label w (label i)) - w i * (∑ j,w j) := by
    rw [show ((H:ℝ)-1)*⟪V,q (label i)⟫ = _ from
      simplex_projection hH shape label w (label i)]
    ring
  have group : (∑ i, w i * classSum label w (label i)) = ∑ r,(classSum label w r)^2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g:=label) (t:=univ) (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_two]
    conv_rhs => lhs; unfold classSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    exact fun i h => by rw [(mem_filter.mp h).2]
  simp_rw [term]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,group,← Finset.sum_mul,pow_two]

structure ClassPattern (label : ι → Fin H) (t : ℕ) (C : Core ι R) : Prop where
  size : Fintype.card ι = H*t
  values : ∀ r a, classSum label (C.sign r) a = -1 ∨ classSum label (C.sign r) a = t
  active : ∀ r j, C.sign r j = -1 → classSum label (C.sign r) (label j) = -1

/-- A sum pattern shared by all relabelings gives a single optimal
placement of the points, constant on classes, in H−1 dimensions. -/
theorem class_upper (hH : 2 ≤ H) {t : ℕ} {cores : T → Core ι R}
    (patterns : ∀ u, ClassPattern label t (cores u)) :
    ∃ p : ι → EuclideanSpace ℝ (Fin (H-1)),
      (∀ i, ‖p i‖=1) ∧ ∀ u, Meets (cores u) p := by
  obtain ⟨q,unit,shape⟩ := JohnsonMix.simplex hH
  let p := fun i => q (label i)
  have hl : (2:ℝ) ≤ H := by exact_mod_cast hH
  have pp (i : ι) : ‖p i‖=1 := unit _
  refine ⟨p,pp,?_⟩
  intro u
  let C := cores u
  have A := patterns u
  have score (r : R) : ‖vec (C.sign r) p‖^2 = (Fintype.card ι:ℝ)+1 := by
    let w := C.sign r
    have total : (∑ a,classSum label w a) = -1 := by
      unfold classSum
      rw [Finset.sum_fiberwise_of_maps_to (g:=label) (fun _ _ => mem_univ _)]
      exact C.balanced r
    have term (a : Fin H) :
        (classSum label w a)^2 = ((t:ℝ)-1)*classSum label w a + t := by
      rcases A.values r a with e|e <;> unfold w C <;> rw [e] <;> ring
    have squares : (∑ a,(classSum label w a)^2) = 1-(t:ℝ)+(H:ℝ)*t := by
      simp_rw [term]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,total]
      simp
    have h := simplex_score hH shape label w
    rw [squares,show (∑ j,w j) = -1 from C.balanced r] at h
    rw [A.size,Nat.cast_mul]
    apply mul_left_cancel₀ (show (H:ℝ)-1 ≠ 0 by linarith)
    exact h.trans (by ring)
  constructor
  · exact fun r => (score r).ge
  · intro r j e
    have h := simplex_projection hH shape label (C.sign r) (label j)
    rw [show classSum label (C.sign r) (label j) = -1 from A.active r j e,C.balanced] at h
    have angle : ⟪vec (C.sign r) p,p j⟫ = -1 := by
      apply mul_left_cancel₀ (show (H:ℝ)-1 ≠ 0 by linarith)
      exact h.trans (by ring)
    change _ ≤ ‖vec (SparseDesigns.flip (C.sign r) j) p‖^2
    rw [vec_flip,norm_add_sq_real,real_inner_smul_right,angle,norm_smul,pp,score]
    norm_num

end IntermediateDesigns
end

#print axioms IntermediateDesigns.representative_bound
#print axioms IntermediateDesigns.external_bound
#print axioms IntermediateDesigns.class_upper
