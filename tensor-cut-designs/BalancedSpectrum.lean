import BalancedGram
import JohnsonMix

/-!
# Support-size witnesses for the balanced case

The squared-norm objective here is tested directly on the affine Gram
family from BalancedGram. At total parameter mass 4 the rank is exactly
the number of positive parameters. A third layer forces that number.
-/

noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix

variable {L : ℕ} {b : Fin L → ℝ}

/-- The unpivoted change of variables x_i ↦ x_i − (∑ x)/2. -/
def shift (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of (fun i j => (if i=j then 1 else 0) - 1/2)

theorem shift_unit (hL : 2 < L) : IsUnit (shift L) := by
  have formula (x : Fin L → ℝ) (i : Fin L) :
      (shift L *ᵥ x) i = x i - (1/2)*∑ j,x j := by
    simp [shift,Matrix.mulVec,dotProduct,sub_mul,ite_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have eq := congrArg (fun v : Fin L → ℝ => ∑ i,v i) h
  simp only [formula,Finset.sum_sub_distrib,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at eq
  have same : (∑ i,x i) = ∑ i,y i := by
    have hl : (2:ℝ) < L := by exact_mod_cast hL
    apply mul_left_cancel₀ (show (L:ℝ)-2 ≠ 0 by linarith)
    linarith
  ext i
  have hi := congrFun h i
  rw [formula,formula,same] at hi
  linarith

theorem form_of_four (mass : (∑ i,b i) = 4) :
    gram b = star (shift L) * diagonal b * shift L := by
  ext i j
  have term (k : Fin L) :
      (star (shift L) * diagonal b) i k * shift L k j =
      (if k=i then (if i=j then b i else 0) else 0) -
      (if k=i then b i/2 else 0) - (if k=j then b j/2 else 0) + b k/4 := by
    rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      star_trivial]
    simp only [shift,Matrix.of_apply]
    by_cases ki : k=i <;> by_cases kj : k=j
    · subst i; subst j; simp only [if_true]; ring
    · subst i; simp only [if_true,if_neg kj]; ring
    · subst j; simp only [if_true,if_neg ki]; ring
    · simp only [if_neg ki,if_neg kj]; ring
  rw [Matrix.mul_apply]
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',mem_univ,if_true,← Finset.sum_div,gram,Matrix.of_apply,mass]
  by_cases eq : i=j
  · subst i; simp only [if_true]; ring
  · rw [if_neg eq,if_neg eq]; ring

def support (b : Fin L → ℝ) := univ.filter (fun i => 0 < b i)

theorem psd_four (hL : 2 < L) (mass : (∑ i,b i)=4) :
    (gram b).PosSemidef ↔ ∀ i, 0 ≤ b i := by
  rw [form_of_four mass,Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (shift_unit hL),Matrix.posSemidef_diagonal_iff]

theorem rank_four (hL : 2 < L) (mass : (∑ i,b i)=4)
    (ps : (gram b).PosSemidef) : (gram b).rank = (support b).card := by
  have pos := (psd_four hL mass).mp ps
  have u := shift_unit hL
  have v : IsUnit (star (shift L)) := by
    rw [Matrix.star_eq_conjTranspose,Matrix.isUnit_conjTranspose]; exact u
  rw [form_of_four mass,Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp v),
    Matrix.rank_diagonal,Fintype.card_subtype]
  apply congrArg Finset.card
  ext i
  simp only [support,Finset.mem_filter,mem_univ,true_and]
  exact ne_comm.trans (lt_iff_le_and_ne.trans (and_iff_right (pos i))).symm

/-- Row scores and their formula in terms of the smallest subset sums. -/
def score (b : Fin L → ℝ) (S : Finset (Fin L)) := quad b (sign S)

theorem score_row (b : Fin L → ℝ) (S : Finset (Fin L)) :
    score b S = (∑ i,b i) + ((L:ℝ)-2*S.card)^2 -
      ((L:ℝ)-2*S.card)*((∑ i,b i) - 2*(∑ i∈S,b i)) := by
  have term (i : Fin L) : b i * sign S i = b i - 2 * (if i∈S then b i else 0) := by
    by_cases h : i∈S <;> simp [sign,h]
    ring
  rw [score,quad,sign_score _ _ (sign_square S),sign_sum]
  simp_rw [term]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter]

theorem score_compl (b : Fin L → ℝ) (S : Finset (Fin L)) : score b Sᶜ = score b S := by
  have e : sign Sᶜ = (-1:ℝ) • sign S := by
    ext i
    by_cases h : i∈S <;> simp [sign,h]
  rw [score,score,e,quad_scale]
  norm_num

theorem score_four (mass : (∑ i,b i)=4) (S : Finset (Fin L)) :
    score b S = ((L:ℝ) - 2*S.card - 2)^2 +
      2*((L:ℝ) - 2*S.card)*(∑ i∈S,b i) := by
  rw [score_row,mass]
  ring

theorem zeros_card (b : Fin L → ℝ) (pos : ∀ i, 0 ≤ b i) :
    (univ.filter (fun i => b i=0)).card + (support b).card = L := by
  have h := Finset.card_filter_add_card_filter_not (s:=univ) (fun i => b i=0)
  have e : (univ.filter (fun i => ¬ b i=0)) = support b := by
    ext i
    simp only [support,Finset.mem_filter,mem_univ,true_and]
    exact ne_comm.trans (lt_iff_le_and_ne.trans (and_iff_right (pos i))).symm
  rwa [e,card_univ,Fintype.card_fin] at h

theorem zero_subset (pos : ∀ i, 0 ≤ b i) {s : ℕ} (hs : (support b).card+s ≤ L) :
    ∃ T : Finset (Fin L), T.card=s ∧ (∑ i∈T,b i)=0 := by
  have c := zeros_card b pos
  have space : s ≤ (univ.filter (fun i => b i=0)).card := by omega
  obtain ⟨T,hT⟩ := Finset.powersetCard_nonempty.mpr space
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hT
  exact ⟨T,sz,Finset.sum_eq_zero (fun i hi => (mem_filter.mp (sub hi)).2)⟩

end JohnsonMix.Balanced
end

noncomputable section
namespace JohnsonMix.Balanced
open Finset Matrix
variable {m : ℕ}

def Passes {L : ℕ} (F : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) (b : Fin L → ℝ) : Prop :=
  ∀ S : Finset (Fin L), S.card ∈ F → z ≤ w S.card * score b S

/-- At most m+1 positive coordinates allow every layer of size below
m to avoid the whole support. Thus redistributing nonnegative mass
cannot decrease any layer minimum. -/
theorem redistribute {b c : Fin (2*m) → ℝ} (pb : ∀ i, 0 ≤ b i)
    (pc : ∀ i, 0 ≤ c i) (same : (∑ i,b i)=∑ i,c i)
    (small : (support b).card ≤ m+1) (S : Finset (Fin (2*m))) :
    ∃ T : Finset (Fin (2*m)), T.card = S.card ∧ score b T ≤ score c S := by
  have low (U : Finset (Fin (2*m))) (size : U.card < m) :
      ∃ T : Finset (Fin (2*m)), T.card=U.card ∧ score b T ≤ score c U := by
    obtain ⟨T,hT,z⟩ := zero_subset pb (s:=U.card) (by omega)
    refine ⟨T,hT,?_⟩
    rw [score_row,score_row,hT,z,same]
    have non : 0 ≤ ((2*m:ℕ):ℝ)-2*U.card :=
      sub_nonneg.mpr (by exact_mod_cast (by omega : 2 * U.card ≤ 2*m))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_nonneg (fun i _ => pc i))
        (by norm_num : (0:ℝ)≤2)) _) non) _
  rcases lt_trichotomy S.card m with h|h|h
  · exact low S h
  · refine ⟨S,rfl,?_⟩
    rw [score_row,score_row,h,same]
    simp
  · have limit : S.card ≤ 2*m := by simpa using Finset.card_le_univ S
    have t : Sᶜ.card < m := by
      rw [Finset.card_compl,Fintype.card_fin]
      omega
    obtain ⟨U,hu,le⟩ := low Sᶜ t
    refine ⟨Uᶜ,?_,?_⟩
    · rw [Finset.card_compl,hu,← Finset.card_compl,compl_compl]
    · rw [score_compl]; rwa [score_compl] at le

theorem one_mass {L : ℕ} (hL : 2 < L) {B : ℝ} (lo : 0 ≤ B) (hi : B ≤ 4) :
    ∃ c : Fin L → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i,c i)=B ∧
      (gram c).PosSemidef ∧ (gram c).rank ≤ 2 ∧ (B=2 → (gram c).rank = 2) := by
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨1,by omega⟩
  have ne : j ≠ i := by simp [i,j]
  let c := fun k : Fin L => if k=i then B else 0
  have pc (k : Fin L) : 0 ≤ c k := by unfold c; split <;> linarith
  have sm : (∑ k,c k)=B := by simp [c]
  have zero : c j=0 := if_neg ne
  have ps := (psd_iff zero).mpr ⟨pc,sm ▸ hi⟩
  refine ⟨c,pc,sm,ps,?_,?_⟩
  · have one : (support c).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      have p := (mem_filter.mp hu).2
      have q := (mem_filter.mp hv).2
      simp [c] at p q
      grind
    have rk := rank_at_zero zero ps
    change (gram c).rank = (support c).card + _ at rk
    split_ifs at rk <;> omega
  · intro eq
    have sf : support c = {i} := by
      ext k
      by_cases h : k=i <;> simp [support,c,eq,h]
    rw [rank_at_zero zero ps,sm,eq]
    change (support c).card + _ = 2
    rw [sf,card_singleton]
    norm_num

/-- Within this Gram family on 2m points, a feasible rank below m+2
already implies a feasible rank at most two. -/
theorem rank_gap (large : 3 ≤ m)
    {F : Finset ℕ} {w : ℕ → ℝ} (weights : ∀ i∈F, 0 ≤ w i) {z : ℝ}
    {b : Fin (2*m) → ℝ} (ps : (gram b).PosSemidef) (feas : Passes F w z b)
    (rank : (gram b).rank ≤ m+1) :
    ∃ c : Fin (2*m) → ℝ, (∑ i,c i) = (∑ i,b i) ∧
      (gram c).PosSemidef ∧ Passes F w z c ∧ (gram c).rank ≤ 2 := by
  obtain ⟨j,hj⟩ : ∃ j, b j=0 := by
    by_contra! none
    have h := rank_lower (b:=b) (by omega) (fun i _ zero => False.elim (none i zero))
    omega
  obtain ⟨pb,hi⟩ := (psd_iff hj).mp ps
  have bound := rank_at_zero hj ps
  change (gram b).rank = (support b).card + _ at bound
  have small : (support b).card ≤ m+1 := by omega
  obtain ⟨c,pc,sm,ok,rk,_⟩ := one_mass (show 2 < 2*m by omega)
    (sum_nonneg (fun i _ => pb i)) hi
  refine ⟨c,sm,ok,?_,rk⟩
  intro S hs
  obtain ⟨T,ht,le⟩ := redistribute pb pc sm.symm small S
  have hT := feas T (by rwa [ht])
  rw [ht] at hT
  exact hT.trans (mul_le_mul_of_nonneg_left le (weights _ hs))

end JohnsonMix.Balanced
end
