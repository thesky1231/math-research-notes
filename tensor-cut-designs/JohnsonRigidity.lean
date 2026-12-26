import JohnsonMix

/-!
# Rigidity of optimal Johnson placements

An equality on a complete orbit allows exchanges of one coordinate.
All orbit values in this file refer to unweighted squared norms.
-/

noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s : ℕ} {p : Fin L → E} {F : Finset ℕ}

/-- All signed rows in one layer have the same squared norm. -/
def Flat (p : Fin L → E) (s : ℕ) : Prop :=
  ∀ S T : Finset (Fin L), S.card = s → T.card = s → energy p S = energy p T

def Interior (L s : ℕ) : Prop := 2 ≤ s ∧ s+2 ≤ L

def StrictMix (L : ℕ) (F : Finset ℕ) : Prop :=
  ∃ i ∈ F, ∃ j ∈ F, delta L i < 0 ∧ 0 < delta L j

def Shape (p : Fin L → E) (c : ℝ) : Prop :=
  ∀ i j, ⟪p i,p j⟫ = if i=j then 1 else c

theorem energy_sub (p : Fin L → E) (S : Finset (Fin L)) :
    energy p S = ‖(∑ i, p i) - (2:ℝ) • (∑ i ∈ S, p i)‖^2 := by
  have term (i : Fin L) :
      sign S i • p i = p i - (2:ℝ) • (if i∈S then p i else 0) := by
    by_cases h : i∈S
    · simp [sign,h,two_smul]
    · simp [sign,h]
  unfold energy
  simp_rw [term]
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,Finset.sum_ite_mem,Finset.univ_inter]

theorem exchange (hp : IsUnitFamily p) (flat : Flat p s)
    {i j : Fin L} {T : Finset (Fin L)} (size : T.card + 1 = s)
    (ni : i∉T) (nj : j∉T) :
    ⟪∑ a,p a, p i - p j⟫ = 2 * ∑ k ∈ T, ⟪p k,p i - p j⟫ := by
  have h := flat (insert i T) (insert j T)
    ((card_insert_of_notMem ni).trans size) ((card_insert_of_notMem nj).trans size)
  rw [energy_sub,energy_sub,sum_insert ni,sum_insert nj,smul_add,smul_add,
    add_comm ((2:ℝ) • p i),add_comm ((2:ℝ) • p j),← sub_sub,← sub_sub] at h
  rw [norm_sub_sq_real,norm_sub_sq_real (y:=(2:ℝ) • p j)] at h
  simp only [real_inner_smul_right,norm_smul,hp i,hp j,inner_sub_left,
    real_inner_smul_left] at h
  rw [← sum_inner,inner_sub_right,inner_sub_right]
  linarith

private theorem fourth_free (hp : IsUnitFamily p) (flat : Flat p s)
    (inside : Interior L s)
    {i j k t : Fin L} (ki : k ≠ i) (kj : k ≠ j) (ti : t ≠ i) (tj : t ≠ j) :
    ⟪p k,p i-p j⟫ = ⟪p t,p i-p j⟫ := by
  let Q : Finset (Fin L) := {i,j,k,t}
  have q4 : Q.card ≤ 4 := by
    have h1 := card_insert_le i ({j,k,t} : Finset (Fin L))
    have h2 := card_insert_le j ({k,t} : Finset (Fin L))
    have h3 := card_insert_le k ({t} : Finset (Fin L))
    have h4 := card_singleton t
    unfold Q
    omega
  have room : s-2 ≤ (univ \ Q).card := by
    have a := Finset.card_le_card_sdiff_add_card (s:=univ) (t:=Q)
    rw [card_univ,Fintype.card_fin] at a
    unfold Interior at inside
    omega
  obtain ⟨R,mem⟩ := Finset.powersetCard_nonempty.mpr room
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp mem
  have dis (a : Fin L) (ha : a∈Q) : a ∉ R :=
    fun h => (mem_sdiff.mp (sub h)).2 ha
  have ni := dis i (by simp [Q])
  have nj := dis j (by simp [Q])
  have nk := dis k (by simp [Q])
  have nt := dis t (by simp [Q])
  have two : R.card + 1 + 1 = s := by unfold Interior at inside; omega
  have e := exchange hp flat (i:=i) (j:=j) (T:=insert k R)
    (by rw [card_insert_of_notMem nk,two]) (by simp [ki.symm,ni]) (by simp [kj.symm,nj])
  have d := exchange hp flat (i:=i) (j:=j) (T:=insert t R)
    (by rw [card_insert_of_notMem nt,two]) (by simp [ti.symm,ni]) (by simp [tj.symm,nj])
  rw [sum_insert nk] at e
  rw [sum_insert nt] at d
  linarith

/-- For a fixed pair of indices the two corresponding Gram columns differ
by a constant outside the diagonal positions. This includes balanced layers. -/
theorem common_difference (hp : IsUnitFamily p) (flat : Flat p s)
    (inside : Interior L s) {i j k : Fin L} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ⟪∑ a,p a,p i-p j⟫ = ((L:ℝ)-2)*⟪p k,p i-p j⟫ := by
  let Q : Finset (Fin L) := {i,j}
  have hq : Q.card = 2 := Finset.card_pair ij
  have size : ((univ \ Q).card:ℝ) = (L:ℝ)-2 := by
    rw [card_sdiff_of_subset (subset_univ _),hq,card_univ,Fintype.card_fin,
      Nat.cast_sub (show 2 ≤ L by unfold Interior at inside; omega)]
    norm_num
  have eq : (∑ t ∈ univ \ Q, ⟪p t,p i-p j⟫) = ((L:ℝ)-2)*⟪p k,p i-p j⟫ := by
    rw [← size,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro t mt
    have n := (mem_sdiff.mp mt).2
    simp [Q] at n
    exact fourth_free hp flat inside n.1 n.2 ki kj
  have cancel : (∑ t ∈ Q, ⟪p t,p i-p j⟫) = 0 := by
    rw [show Q={i,j} by rfl,sum_pair ij]
    simp only [inner_sub_right,real_inner_self_eq_norm_sq,hp i,hp j,
      real_inner_comm (p i) (p j)]
    ring
  rw [sum_inner,← Finset.sum_sdiff (s₁:=Q) (subset_univ _),cancel,add_zero]
  exact eq

theorem off_center (hp : IsUnitFamily p) (flat : Flat p s)
    (inside : Interior L s) {i j k : Fin L} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ((L:ℝ) - 2*s)*⟪p k,p i-p j⟫ = 0 := by
  let Q : Finset (Fin L) := {i,j}
  have room : s-1 ≤ (univ \ Q).card := by
    rw [card_sdiff_of_subset (subset_univ _),show Q.card=2 from card_pair ij,
      card_univ,Fintype.card_fin]
    unfold Interior at inside
    omega
  obtain ⟨R,m⟩ := powersetCard_nonempty.mpr room
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  have ex := exchange hp flat (i:=i) (j:=j) (T:=R) (by unfold Interior at inside; omega)
    (fun h => (mem_sdiff.mp (sub h)).2 (by simp [Q]))
    (fun h => (mem_sdiff.mp (sub h)).2 (by simp [Q]))
  have size : (R.card:ℝ) = (s:ℝ)-1 := by
    rw [sz,Nat.cast_sub (show 1 ≤ s by unfold Interior at inside; omega)]
    norm_num
  have eq : (∑ t ∈ R, ⟪p t,p i-p j⟫) = ((s:ℝ)-1)*⟪p k,p i-p j⟫ := by
    rw [← size,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro t mt
    have n := (mem_sdiff.mp (sub mt)).2
    simp [Q] at n
    exact fourth_free hp flat inside n.1 n.2 ki kj
  rw [eq] at ex
  linarith [common_difference hp flat inside ij ki kj]

end JohnsonMix
end

noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s : ℕ} {p : Fin L → E} {F : Finset ℕ}

theorem tight_rows (hL : 2 ≤ L) (hp : IsUnitFamily p) {z : ℝ}
    (hit : ∀ S ∈ orbit L s, z ≤ energy p S)
    (exactMean : line L s (correlation p) = z) :
    ∀ S ∈ orbit L s, energy p S = z := by
  have eq : (∑ _S ∈ orbit L s, z) = ∑ S ∈ orbit L s, energy p S := by
    rw [orbit_sum hL s hp,exactMean,Finset.sum_const,nsmul_eq_mul]
  exact fun S h => ((Finset.sum_eq_sum_iff_of_le hit).mp eq S h).symm

theorem mixed_rows (hL : 2 ≤ L) (valid : Valid L F) (mix : StrictMix L F)
    (hp : IsUnitFamily p) (hit : Meets F (fun _ => 1) p L) :
    correlation p = 0 ∧ ∀ s∈F, Flat p s := by
  obtain ⟨i,hi,j,hj,neg,pos⟩ := mix
  have e := mixed_centroid hL valid hp hi hj neg pos hit
  have z : correlation p = 0 := by simp [correlation,e]
  refine ⟨z,?_⟩
  intro s hs S T fs ft
  have h : ∀ R ∈ orbit L s, (L:ℝ) ≤ energy p R := by
    intro R hR
    simpa only [one_mul] using hit R (by rwa [mem_orbit.mp hR])
  have t := tight_rows hL hp h (by simp [line,z])
  exact (t _ (mem_orbit.mpr fs)).trans (t _ (mem_orbit.mpr ft)).symm

def EqualRows (p : Fin L → E) := ∀ i j, ⟪∑ a,p a,p i-p j⟫ = 0

theorem singleton_rows (hp : IsUnitFamily p) (flat : Flat p 1) : EqualRows p := by
  intro i j
  simpa using exchange hp flat (i:=i) (j:=j) (T:=∅) (by simp) (by simp) (by simp)

private theorem complement_energy (p : Fin L → E) (S : Finset (Fin L)) :
    energy p Sᶜ = energy p S := by
  have eq (i : Fin L) : sign Sᶜ i = - sign S i := by
    by_cases h : i∈S <;> simp [sign,h]
  simp [energy,eq,Finset.sum_neg_distrib]

theorem complement_singleton (flat : Flat p (L-1)) : Flat p 1 := by
  intro S T hs ht
  rw [← complement_energy p S,← complement_energy p T]
  exact flat _ _ (by rw [Finset.card_compl,Fintype.card_fin,hs])
    (by rw [Finset.card_compl,Fintype.card_fin,ht])

private theorem short_zero (hp : IsUnitFamily p) (small : L ≤ 3) (h : EqualRows p)
    {i j k : Fin L} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ⟪p k,p i-p j⟫ = 0 := by
  have eq : ({k,i,j} : Finset (Fin L)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem (by simp [ki,kj]),card_pair ij]
    omega
  have t := h i j
  rw [← eq,sum_insert (by simp [ki,kj]),sum_pair ij] at t
  simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,hp i,hp j,
    real_inner_comm (p i) (p j)] at t
  rw [inner_sub_right]
  linarith

private theorem difference_zero (hp : IsUnitFamily p) (flat : Flat p s)
    (inside : Interior L s) (extra : 2*s ≠ L ∨ EqualRows p)
    {i j k : Fin L} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ⟪p k,p i-p j⟫ = 0 := by
  rcases extra with unbalanced|rows
  · have n : (L:ℝ) - 2*s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast unbalanced.symm)
    exact (mul_eq_zero.mp (off_center hp flat inside ij ki kj)).resolve_left n
  · have e := common_difference hp flat inside ij ki kj
    rw [rows] at e
    have n : (L:ℝ) - 2 ≠ 0 := by
      have h : 4 ≤ L := by unfold Interior at inside; omega
      have q : (4:ℝ) ≤ L := by exact_mod_cast h
      linarith
    exact (mul_eq_zero.mp e.symm).resolve_left n

private theorem shape_of_differences (hL : 2 ≤ L) (hp : IsUnitFamily p)
    (zero : ∀ {i j k : Fin L}, i≠j → k≠i → k≠j → ⟪p k,p i-p j⟫=0) :
    Shape p (correlation p) := by
  let a : Fin L := ⟨0,by omega⟩
  let b : Fin L := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  let c := ⟪p a,p b⟫
  have step (k i j : Fin L) (ki : k ≠ i) (kj : k ≠ j) :
      ⟪p k,p i⟫ = ⟪p k,p j⟫ := by
    by_cases same : i=j
    · rw [same]
    have h := zero same ki kj
    rwa [inner_sub_right,sub_eq_zero] at h
  have gram : Shape p c := by
    intro i j
    split
    next h => subst j; rw [real_inner_self_eq_norm_sq,hp i]; norm_num
    next ne =>
      by_cases ia : i=a
      · subst i
        exact step a j b ne ab
      · rw [step i j a ne ia,real_inner_comm (p a) (p i)]
        exact step a i b (Ne.symm ia) ab
  have r := row_of_gram gram (fun _ => 1) (by simp)
  simp only [one_smul,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at r
  have e : correlation p = c := by
    have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
    have n : (L:ℝ)*((L:ℝ)-1) ≠ 0 := by nlinarith
    rw [correlation,div_eq_iff n]
    linarith
  rwa [e]

/-- Only the endpoints and an exactly balanced layer escape this test. -/
def Detects (L : ℕ) (F : Finset ℕ) :=
  L ≤ 3 ∨ ∃ t∈F, 0 < t ∧ t < L ∧ 2*t ≠ L

private theorem inner_or_small (hL : 2 ≤ L) (hs : s ≤ L) (neg : delta L s < 0) :
    (L ≤ 3 ∧ (s = 1 ∨ s = L-1)) ∨ Interior L s := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have bl : (s:ℝ) ≤ L := by exact_mod_cast hs
  unfold delta at neg
  by_cases e : s=0 ∨ s=L
  · rcases e with e|e <;> rw [e] at neg <;> push_cast at neg <;> nlinarith
  by_cases side : s=1 ∨ s=L-1
  · left
    refine ⟨?_,side⟩
    by_contra! fail
    have big : (4:ℝ) ≤ L := by exact_mod_cast (by omega : 4≤L)
    rcases side with side|side
    · rw [side] at neg
      norm_num at neg
      nlinarith
    · have cast : (s:ℝ)+1=L := by exact_mod_cast (by omega : s+1=L)
      rw [show (s:ℝ)=(L:ℝ)-1 by linarith] at neg
      nlinarith
  · right
    unfold Interior
    omega

/-- Rigidity in a strict mixture. If some nontrivial layer is unbalanced
(or L ≤ 3), every maximizing family is orthonormal. -/
theorem mixed_orthonormal (hL : 2 ≤ L) (valid : Valid L F) (mix : StrictMix L F)
    (test : Detects L F) (hp : IsUnitFamily p) (hit : Meets F (fun _ => 1) p L) :
    Orthonormal ℝ p := by
  obtain ⟨c,flat⟩ := mixed_rows hL valid mix hp hit
  obtain ⟨s,hs,_,_,neg,_⟩ := mix
  have sing (t : ℕ) (ht : t∈F) (side : t=1 ∨ t=L-1) : EqualRows p := by
    rcases side with rfl|rfl
    · exact singleton_rows hp (flat _ ht)
    · exact singleton_rows hp (complement_singleton (flat _ ht))
  apply orthonormal_iff_ite.mpr
  change Shape p 0
  rw [← c]
  apply shape_of_differences hL hp
  intro i j k ij ki kj
  rcases inner_or_small hL (valid s hs) neg with ⟨a,b⟩|inside
  · exact short_zero hp a (sing s hs b) ij ki kj
  · rcases test with small|⟨t,ht,pt,tl,off⟩
    · unfold Interior at inside
      omega
    by_cases side : t=1 ∨ t=L-1
    · exact difference_zero hp (flat s hs) inside (Or.inr (sing t ht side)) ij ki kj
    · exact difference_zero hp (flat t ht) (by unfold Interior; omega) (Or.inl off) ij ki kj

/-- A single subcritical complete layer has only simplex optimizers. -/
theorem subcritical_shape (hL : 2 ≤ L) (hs : s ≤ L) (neg : delta L s < 0)
    (hp : IsUnitFamily p) (hit : ∀ S ∈ orbit L s, line L s (lower L) ≤ energy p S) :
    Shape p (lower L) := by
  have meets : Meets {s} (fun _ => 1) p (line L s (lower L)) := by
    intro S h
    rw [one_mul]
    exact hit S (mem_orbit.mpr (mem_singleton.mp h))
  have valid : Valid L {s} := by simpa [Valid] using hs
  have ub := average_bound hL valid hp meets s (mem_singleton_self _)
  have lb := (correlation_mem hL hp).1
  have exactC : correlation p = lower L := by
    have e : line L s (lower L) ≤ line L s (correlation p) := by simpa using ub
    unfold line at e
    by_contra ne
    have t := lt_of_le_of_ne lb (Ne.symm ne)
    linarith [mul_lt_mul_of_neg_left t neg]
  have same := tight_rows hL hp hit (by rw [exactC])
  have flat : Flat p s := fun S T u v =>
    (same _ (mem_orbit.mpr u)).trans (same _ (mem_orbit.mpr v)).symm
  have zero : ∑ a,p a = 0 := by
    have hl : (2:ℝ)≤L := by exact_mod_cast hL
    have n : (L:ℝ)*((L:ℝ)-1) ≠ 0 := by nlinarith
    rw [correlation,div_eq_iff n,lower,← mul_assoc,mul_right_comm,
      div_mul_cancel₀ _ (by linarith : (L:ℝ)-1 ≠ 0)] at exactC
    exact norm_eq_zero.mp (by nlinarith)
  have rows : EqualRows p := by intro i j; rw [zero,inner_zero_left]
  rw [← exactC]
  apply shape_of_differences hL hp
  intro i j k ij ki kj
  rcases inner_or_small hL hs neg with ⟨sm,_⟩|inside
  · exact short_zero hp sm rows ij ki kj
  · exact difference_zero hp flat inside (Or.inr rows) ij ki kj

end JohnsonMix
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L s : ℕ} {p : Fin L → E} {F : Finset ℕ}

/-- In the balanced case an additive off-diagonal part can remain. -/
def AdditiveGram (p : Fin L → E) (a : Fin L → ℝ) : Prop :=
  ∀ i j, ⟪p i,p j⟫ = if i=j then 1 else a i + a j

/-- When the centroid is fixed, the exchange equations identify the
off-diagonal coefficients from the Gram row sums. -/
theorem additive_shape (hp : IsUnitFamily p) (flat : Flat p s) (inside : Interior L s)
    (center : ‖∑ i,p i‖^2=(L:ℝ)) :
    ∃ a : Fin L → ℝ, AdditiveGram p a ∧ (∑ i,a i)=0 ∧
      ∀ i, ((L:ℝ)-2)*a i = ⟪∑ j,p j,p i⟫-1 := by
  have four : (4:ℝ) ≤ L := by
    exact_mod_cast (show 4 ≤ L by unfold Interior at inside; omega)
  have nz : (L:ℝ)-2 ≠ 0 := by linarith
  let a := fun i => (⟪∑ j,p j,p i⟫-1)/((L:ℝ)-2)
  have coeff (i : Fin L) : ((L:ℝ)-2)*a i = ⟪∑ j,p j,p i⟫-1 :=
    mul_div_cancel₀ _ nz
  have sa : (∑ i,a i)=0 := by
    apply mul_left_cancel₀ nz
    rw [Finset.mul_sum]
    simp_rw [coeff]
    rw [Finset.sum_sub_distrib,← inner_sum,real_inner_self_eq_norm_sq,center]
    simp
  refine ⟨a,?_,sa,coeff⟩
  intro i j
  split
  next eq => subst j; rw [real_inner_self_eq_norm_sq,hp i]; norm_num
  next ne =>
    have same (t : Fin L) (tt : i ≠ t) :
        ⟪p i,p t⟫ = (⟪p i,p j⟫ - a j) + a t := by
      by_cases h : t=j
      · subst t
        ring
      have e := common_difference hp flat inside h tt ne
      rw [inner_sub_right,inner_sub_right] at e
      apply mul_left_cancel₀ nz
      linarith [coeff t,coeff j]
    let U := univ.erase i
    have su : (U.card:ℝ) = (L:ℝ)-1 := by
      simp only [U,cast_card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have id1 : ⟪p i,∑ j,p j⟫ = 1 + ∑ t∈U, ⟪p i,p t⟫ := by
      rw [inner_sum,← Finset.add_sum_erase _ (fun t => ⟪p i,p t⟫) (mem_univ i),
        real_inner_self_eq_norm_sq,hp i,one_pow]
    have id2 : a i + ∑ t∈U, a t = 0 := (Finset.add_sum_erase _ a (mem_univ i)).trans sa
    have id3 : (∑ t∈U, ⟪p i,p t⟫) =
        (∑ t∈U, ((⟪p i,p j⟫-a j)+a t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact same t (Ne.symm (mem_erase.mp ht).1)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,su] at id3
    rw [real_inner_comm] at id1
    apply mul_left_cancel₀ (show (L:ℝ)-1 ≠ 0 by linarith)
    linarith [coeff i]

/-- Past four vectors, the remaining additive freedom cannot introduce
a null direction in the zero-sum coefficient subspace. -/
theorem additive_positive (large : 4 < L) (hp : IsUnitFamily p)
    (center : ‖∑ i,p i‖^2=(L:ℝ)) {a : Fin L → ℝ}
    (coeff : ∀ i, ((L:ℝ)-2)*a i = ⟪∑ j,p j,p i⟫-1) (i : Fin L) : 0 < 1 - 2*a i := by
  have hl : (4:ℝ) < L := by exact_mod_cast large
  have t := real_inner_le_norm (∑ j,p j) (p i)
  rw [hp i,mul_one] at t
  have strict : 2*‖∑ j,p j‖ < (L:ℝ) := by
    by_contra! no
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L) no 2
    nlinarith
  apply pos_of_mul_pos_right _ (by linarith : 0 ≤ (L:ℝ)-2)
  linarith [coeff i]

theorem gram_quadratic {a : Fin L → ℝ} (g : AdditiveGram p a) (u : Fin L → ℝ) :
    ‖∑ i,u i • p i‖^2 =
      (∑ i,(1-2*a i)*(u i)^2) + 2*(∑ i,u i)*(∑ i,a i*u i) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right]
  have term (i j : Fin L) : u j*(u i*⟪p i,p j⟫) =
      (if i=j then (1-2*a i)*(u i)^2 else 0) +
      ((a i*u i)*u j + u i*(a j*u j)) := by
    rw [g]
    by_cases h : i=j
    · subst j
      simp only [if_true]
      ring
    · simp only [if_neg h]
      ring
  simp_rw [term]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  ring

theorem additive_dimension [FiniteDimensional ℝ E]
    {a : Fin L → ℝ} (g : AdditiveGram p a) (pos : ∀ i, 0 < 1 - 2*a i) :
    L-1 ≤ Module.finrank ℝ E := by
  cases L with
  | zero => simp
  | succ n =>
    have li : LinearIndependent ℝ (fun i : Fin n => p i.succ-p 0) := by
      rw [Fintype.linearIndependent_iff]
      intro x eq i
      let u := Fin.cons (α:=fun _ : Fin (n+1) => ℝ) (-(∑ t,x t)) x
      have su : (∑ j,u j) = 0 := by simp [u,Fin.sum_univ_succ]
      have vec : (∑ j,u j • p j)=0 := by
        rw [Fin.sum_univ_succ]
        simp only [u,Fin.cons_zero,Fin.cons_succ,neg_smul,Finset.sum_smul]
        simp only [smul_sub,Finset.sum_sub_distrib] at eq
        rw [add_comm,← sub_eq_add_neg]
        exact eq
      have q := gram_quadratic g u
      rw [vec,norm_zero,su] at q
      have t : (∑ j,(1-2*a j)*(u j)^2) = 0 := by linarith
      have each := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (pos j).le (sq_nonneg (u j)))).mp t i.succ (mem_univ _)
      have zero := (mul_eq_zero.mp each).resolve_left (pos i.succ).ne'
      have : u i.succ = 0 := by nlinarith
      simpa [u] using this
    simpa using li.fintype_card_le_finrank

theorem simplex_dimension [FiniteDimensional ℝ E]
    (hL : 2 ≤ L) (g : Shape p (lower L)) : L-1 ≤ Module.finrank ℝ E := by
  apply additive_dimension (a:=fun _ => lower L/2) (p:=p)
  · intro i j
    rw [g]
    split <;> ring
  · intro i
    linarith [lower_nonpos hL]

end JohnsonMix
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

/-- Adjoin a distinguished unit vector in the span of n others.
The parameter t is its correlation with each of the old vectors. -/
private theorem pole {n : ℕ} (hn : 1 ≤ n) {t c : ℝ}
    (ht : t ≠ 0) (hc : 2 ≤ n → c ∈ Set.Icc (lower n) 1)
    (relation : (n:ℝ)*t^2 = 1+((n:ℝ)-1)*c) :
    ∃ p : Fin (n+1) → EuclideanSpace ℝ (Fin n),
      IsUnitFamily p ∧ (∀ i : Fin n, ⟪p 0,p i.succ⟫ = t) ∧
      (∀ i j : Fin n, ⟪p i.succ,p j.succ⟫ = if i=j then 1 else c) := by
  obtain ⟨q,g⟩ : ∃ q : Fin n → EuclideanSpace ℝ (Fin n), Shape q c := by
    by_cases h : 2 ≤ n
    · obtain ⟨q,_,g⟩ := equicorrelated h (hc h)
      exact ⟨q,g⟩
    · have one : n=1 := by omega
      subst n
      refine ⟨fun i => EuclideanSpace.single i 1,?_⟩
      intro i j
      have eq := Subsingleton.elim i j
      subst j
      simp
  let u := ∑ i,q i
  have uq (i : Fin n) : ⟪u,q i⟫ = (n:ℝ)*t^2 := by
    have e (j : Fin n) : ⟪q j,q i⟫ = c + (if j=i then 1-c else 0) := by
      rw [g]; split <;> ring
    unfold u
    rw [sum_inner]
    simp_rw [e]
    simp [Finset.sum_add_distrib]
    linarith
  have uu : ⟪u,u⟫ = ((n:ℝ)*t)^2 := by
    calc
      _ = ∑ i, ⟪u,q i⟫ := inner_sum _ _ _
      _ = _ := by simp [uq]; ring
  let x := ((n:ℝ)*t)⁻¹ • u
  have nn : (n:ℝ) ≠ 0 := by positivity
  have xx : ⟪x,x⟫ = 1 := by
    rw [show x=((n:ℝ)*t)⁻¹ • u by rfl,real_inner_smul_left,real_inner_smul_right,uu]
    field_simp
  have xq (i : Fin n) : ⟪x,q i⟫ = t := by
    unfold x
    rw [real_inner_smul_left,uq]
    field_simp
  let p := Fin.cons (α:=fun _ : Fin (n+1) => EuclideanSpace ℝ (Fin n)) x q
  refine ⟨p,?_,fun i => by simpa [p] using xq i,fun i j => by simpa [p] using g i j⟩
  intro i
  have e : ⟪p i,p i⟫ = 1 := by
    cases i using Fin.cases with
    | zero => simpa [p] using xx
    | succ j => simpa [p] using g j j
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg (p i)]

/-- A regular simplex on L points in precisely L−1 dimensions. -/
theorem simplex {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin (L-1)), IsUnitFamily p ∧ Shape p (lower L) := by
  cases L with
  | zero => omega
  | succ n =>
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have eq : lower (n+1) = -1 / (n:ℝ) := by simp [lower]
    have nonzero : lower (n+1) ≠ 0 := (lower_lt_zero hL).ne
    have lo : 2 ≤ n → lower (n+1) ∈ Set.Icc (lower n) 1 := by
      intro h
      refine ⟨?_,(lower_nonpos hL).trans zero_le_one⟩
      have hn : (2:ℝ) ≤ n := by exact_mod_cast h
      rw [eq,lower,div_le_div_iff₀ (by linarith) pn]
      linarith
    have rel : (n:ℝ)*(lower (n+1))^2 = 1+((n:ℝ)-1)*lower (n+1) := by
      rw [eq]
      field_simp
      ring
    obtain ⟨p,hp,xq,qq⟩ := pole (show 1 ≤ n by omega) nonzero lo rel
    refine ⟨p,hp,?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [if_pos rfl,real_inner_self_eq_norm_sq,hp 0,one_pow]
    · rw [if_neg (Ne.symm (Fin.succ_ne_zero _)),xq]
    · rw [real_inner_comm]; simp [xq]
    · simp [qq]

/-- An additive off-diagonal Gram matrix of total coefficient zero has
the orthogonal score on every balanced or constant-sign row. -/
theorem additive_scores {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℕ} {p : Fin L → E} {a : Fin L → ℝ} (g : AdditiveGram p a)
    (sa : (∑ i,a i)=0) (S : Finset (Fin L))
    (kind : S.card=0 ∨ S.card=L ∨ 2*S.card=L) : energy p S = L := by
  rw [energy,gram_quadratic g]
  have f (i : Fin L) : (sign S i)^2 = 1 := by rw [pow_two,sign_square]
  simp only [f,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum,sa]
  have zero : (∑ i, sign S i) * (∑ i, a i * sign S i) = 0 := by
    rcases kind with h|h|h
    · have e := Finset.card_eq_zero.mp h
      simp [e,sign,sa]
    · have e : S=univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin,h])
      simp [e,sign,sa]
    · have e : (2:ℝ)*S.card = L := by exact_mod_cast h
      rw [sign_sum,e,sub_self,zero_mul]
  rw [mul_assoc,zero]
  simp

/-- A configuration in L−1 dimensions for the mixture of endpoint and
balanced layers. Its first vector is parallel to the sum of the others. -/
theorem cap {L : ℕ} (hL : 4 < L) :
    ∃ p : Fin L → EuclideanSpace ℝ (Fin (L-1)), IsUnitFamily p ∧
      ∀ S : Finset (Fin L), S.card=0 ∨ S.card=L ∨ 2*S.card=L → energy p S = L := by
  cases L with
  | zero => omega
  | succ n =>
    have hn : (4:ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    let r := Real.sqrt ((n:ℝ)+1)
    let t := 1/(r+1)
    let c := -(2*t)/((n:ℝ)-1)
    have sr : r^2=(n:ℝ)+1 := Real.sq_sqrt (by linarith)
    have br : 1 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
    have pt : 0 < t := by unfold t; positivity
    have bt : 2*t ≤ 1 := by
      rw [show t = 1/(r+1) by rfl, ← mul_div_assoc,div_le_iff₀ (by linarith)]
      linarith
    have pc : ((n:ℝ)-1)*c = -(2*t) := mul_div_cancel₀ _ (by linarith)
    have bounds : c ∈ Set.Icc (lower n) 1 := by
      rw [Set.mem_Icc,lower]
      unfold c
      have den : 0 < (n:ℝ)-1 := by linarith
      rw [div_le_div_iff_of_pos_right den,div_le_iff₀ den]
      constructor <;> linarith
    have rel : (n:ℝ)*t^2 = 1+((n:ℝ)-1)*c := by
      rw [pc]
      unfold t
      field_simp
      nlinarith
    obtain ⟨p,hp,xq,qq⟩ := pole (show 1 ≤ n by omega) pt.ne' (fun _ => bounds) rel
    let a := Fin.cons (α:=fun _ : Fin (n+1) => ℝ) (t-c/2) (fun _ => c/2)
    have sa : (∑ i,a i)=0 := by
      simp [a,Fin.sum_univ_succ]
      linarith
    have g : AdditiveGram p a := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · rw [if_pos rfl,real_inner_self_eq_norm_sq,hp 0,one_pow]
      · rw [if_neg (Ne.symm (Fin.succ_ne_zero _))]
        simp [a,xq]
      · rw [real_inner_comm]
        simp [a,xq]
      · simp [a,qq]
    exact ⟨p,hp,additive_scores g sa⟩

end JohnsonMix
end
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace
variable {L D s : ℕ} {F : Finset ℕ}

/-- The set of dimensions permitting an unweighted guarantee of z. -/
def dimensions (L : ℕ) (F : Finset ℕ) (z : ℝ) : Set ℕ :=
  {D | ∃ p : Fin L → EuclideanSpace ℝ (Fin D),
    IsUnitFamily p ∧ Meets F (fun _ => 1) p z}

theorem dimensions_positive {z : ℝ} (hL : 2 ≤ L) (ok : D ∈ dimensions L F z) : 1 ≤ D := by
  obtain ⟨p,hp,_⟩ := ok
  by_contra! zero
  have eq : D=0 := by omega
  subst D
  let i : Fin L := ⟨0,by omega⟩
  have h := hp i
  rw [Subsingleton.elim (p i) 0,norm_zero] at h
  norm_num at h

private theorem row_exact {p : Fin L → EuclideanSpace ℝ (Fin D)}
    {c : ℝ} (g : Shape p c) (S : Finset (Fin L)) : energy p S = line L S.card c := by
  rw [energy,row_of_gram g _ (sign_square S),Fintype.card_fin,sign_sum]
  unfold line delta
  ring

theorem simplex_attains (hL : 2 ≤ L) {z : ℝ}
    (h : ∀ s∈F, z ≤ line L s (lower L)) : L-1 ∈ dimensions L F z := by
  obtain ⟨p,hp,g⟩ := simplex hL
  refine ⟨p,hp,?_⟩
  intro S hs
  rw [one_mul,row_exact g]
  exact h _ hs

theorem collinear_attains {z : ℝ} (h : ∀ s∈F, z ≤ line L s 1) : 1 ∈ dimensions L F z := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p := fun _ : Fin L => e
  have hp : IsUnitFamily p := by intro i; simp [p,e]
  have g : Shape p 1 := by
    intro i j
    simp [p,show ‖e‖=1 by simp [e]]
  refine ⟨p,hp,?_⟩
  intro S hs
  rw [one_mul,row_exact g]
  exact h _ hs

/-- For a single complete layer the minimum dimension is L−1 exactly
in the subcritical case, and one dimension always suffices otherwise. -/
theorem single_layer (hL : 2 ≤ L) (hs : s ≤ L) :
    let c := if delta L s < 0 then lower L else 1
    let d := if delta L s < 0 then L-1 else 1
    IsGreatest (guarantees L {s} (fun _ => 1)) (line L s c) ∧
    IsLeast (dimensions L {s} (line L s c)) d := by
  have valid : Valid L {s} := by simpa [Valid] using hs
  have bound (z : ℝ) (hz : z ∈ guarantees L {s} (fun _ => 1)) :
      ∃ c ∈ Set.Icc (lower L) 1, z ≤ line L s c := by
    obtain ⟨c,hc,h⟩ := (guarantee_iff hL valid _ _).mp hz
    exact ⟨c,hc,by simpa using h s (mem_singleton_self _)⟩
  dsimp only
  by_cases neg : delta L s < 0
  · rw [if_pos neg,if_pos neg]
    have ok : L-1 ∈ dimensions L {s} (line L s (lower L)) :=
      simplex_attains hL (by simp)
    refine ⟨⟨⟨_,ok⟩,?_⟩,⟨ok,?_⟩⟩
    · intro z hz
      obtain ⟨c,hc,h⟩ := bound z hz
      exact h.trans (add_le_add_right (mul_le_mul_of_nonpos_left hc.1 neg.le) _)
    · rintro D ⟨p,hp,h⟩
      have shape := subcritical_shape hL hs neg hp (by
        intro S m
        simpa using h S (mem_singleton.mpr (mem_orbit.mp m)))
      simpa using simplex_dimension hL shape
  · rw [if_neg neg,if_neg neg]
    have ok : 1 ∈ dimensions L {s} (line L s 1) := collinear_attains (by simp)
    refine ⟨⟨⟨_,ok⟩,?_⟩,⟨ok,fun _ h => dimensions_positive hL h⟩⟩
    intro z hz
    obtain ⟨c,hc,h⟩ := bound z hz
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc.2 (le_of_not_gt neg)) _)

private theorem exceptional_four {F : Finset ℕ}
    (kinds : ∀ s∈F, s=0 ∨ s=4 ∨ 2*s=4) : 1 ∈ dimensions 4 F 4 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p := fun i : Fin 4 => if i=0 then -e else e
  let a := fun i : Fin 4 => if i=0 then (-3/2:ℝ) else 1/2
  have hp : IsUnitFamily p := by intro i; unfold p; split <;> simp [e]
  have g : AdditiveGram p a := by
    intro i j
    have h : ‖e‖ = 1 := by simp [e]
    simp only [p,a]
    split_ifs <;> first | exfalso; omega | norm_num [h]
  have sum : (∑ i,a i)=0 := by
    norm_num [a,Fin.sum_univ_four,show (2:Fin 4) ≠ 0 by decide,
      show (3:Fin 4) ≠ 0 by decide]
  refine ⟨p,hp,?_⟩
  intro S hs
  rw [one_mul,additive_scores g sum S (kinds _ hs)]
  norm_num

/-- In a strict mixture the exceptional case consists precisely of
an endpoint and the balanced level (one or both endpoints are allowed),
in even size at least four. -/
def strictDimension (L : ℕ) (F : Finset ℕ) : ℕ := by
  classical
  exact if Detects L F then L else if L=4 then 1 else L-1

theorem strict_dimension (hL : 2 ≤ L) (valid : Valid L F) (mix : StrictMix L F) :
    IsLeast (dimensions L F L) (strictDimension L F) := by
  classical
  unfold strictDimension
  by_cases good : Detects L F
  · rw [if_pos good]
    constructor
    · obtain ⟨p,hp,e⟩ := constant_levels hL (c:=0) ⟨lower_nonpos hL,zero_le_one⟩
      exact ⟨p,hp,fun S _ => by rw [e]; simp [line]⟩
    · rintro D ⟨p,hp,h⟩
      have o := mixed_orthonormal hL valid mix good hp h
      simpa using o.linearIndependent.fintype_card_le_finrank
  · rw [if_neg good]
    have big : 3 < L := lt_of_not_ge (fun h => good (Or.inl h))
    have kinds (s : ℕ) (hs : s∈F) : s=0 ∨ s=L ∨ 2*s=L := by
      have h := valid s hs
      by_contra! no
      exact good (Or.inr ⟨s,hs,by omega,by omega,by omega⟩)
    by_cases four : L=4
    · subst L
      norm_num
      exact ⟨exceptional_four kinds,fun _ h => dimensions_positive hL h⟩
    · rw [if_neg four]
      have large : 4 < L := by omega
      constructor
      · obtain ⟨p,hp,score⟩ := cap large
        exact ⟨p,hp,fun S hs => by rw [score S (kinds _ hs),one_mul]⟩
      · rintro D ⟨p,hp,h⟩
        obtain ⟨_,flat⟩ := mixed_rows hL valid mix hp h
        obtain ⟨s,hs,j,hj,neg,pos⟩ := mix
        have ctr := mixed_centroid hL valid hp hs hj neg pos h
        have inside := (inner_or_small hL (valid s hs) neg).resolve_left (by omega)
        obtain ⟨a,g,_,eq⟩ := additive_shape hp (flat _ hs) inside ctr
        simpa using additive_dimension g (additive_positive large hp ctr eq)

end JohnsonMix
end

#print axioms JohnsonMix.single_layer
#print axioms JohnsonMix.mixed_orthonormal
#print axioms JohnsonMix.strict_dimension
noncomputable section
namespace JohnsonMix
open Finset
open scoped RealInnerProductSpace

private theorem four_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d x : E} (total : x=a+b+c+d)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (eb : ⟪x,a-b⟫=0) (ec : ⟪x,a-c⟫=0) (ed : ⟪x,a-d⟫=0) :
    ⟪x-(2:ℝ) • (a+b),x-(2:ℝ) • (a+c)⟫ = 0 := by
  subst x
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_right,real_inner_comm,
    real_inner_self_eq_norm_sq,ha,hb,hc,hd] at eb ec ed ⊢
  linarith

/-- In the small borderline case L=4, the three balanced rows are
nonzero and mutually orthogonal when the singleton rows are equal. -/
private theorem four_lower {D : ℕ} {p : Fin 4 → EuclideanSpace ℝ (Fin D)}
    (hp : IsUnitFamily p) (h : Flat p 1) (hit : ∀ S ∈ orbit 4 2, 4 ≤ energy p S) :
    3 ≤ D := by
  let q := fun i : Fin 3 => (∑ j,p j) - (2:ℝ) • (p 0 + p i.succ)
  have nz (i : Fin 3) : q i ≠ 0 := by
    have ne : (0:Fin 4) ≠ i.succ := Ne.symm (Fin.succ_ne_zero _)
    have t := hit {0,i.succ} (mem_orbit.mpr (Finset.card_pair ne))
    rw [energy_sub,Finset.sum_pair ne] at t
    change 4 ≤ ‖q i‖^2 at t
    intro eq
    rw [eq,norm_zero] at t
    norm_num at t
  have orth : Pairwise (fun i j => ⟪q i,q j⟫=0) := by
    have eq := singleton_rows hp h
    intro i j ne
    have t : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    let U : Finset (Fin 4) := {0,i.succ,j.succ}
    have h0 : (0:Fin 4) ∉ ({i.succ,j.succ}:Finset (Fin 4)) := by
      simp [Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]
    have card : U.card = 3 := by rw [show U = {0,i.succ,j.succ} by rfl,
      card_insert_of_notMem h0,card_pair t]
    have size : (univ \ U).card=1 := by
      rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin,card]
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp size
    have total : (∑ u,p u)=p 0+p i.succ+p j.succ+p k := by
      rw [← Finset.sum_sdiff (s₁:=U) (subset_univ _),hk,Finset.sum_singleton,
        show U={0,i.succ,j.succ} by rfl,Finset.sum_insert h0,Finset.sum_pair t]
      abel
    exact four_inner total (hp _) (hp _) (hp _) (hp _) (eq _ _) (eq _ _) (eq _ _)
  have li : LinearIndependent ℝ q := linearIndependent_of_ne_zero_of_inner_eq_zero nz orth
  simpa using li.fintype_card_le_finrank

variable {L s : ℕ} {F : Finset ℕ}

private theorem critical_dimension (hL : 2 ≤ L) (valid : Valid L F)
    {i j : ℕ} (hi : i∈F) (hj : j∈F) (neg : delta L i < 0) (zero : delta L j = 0)
    {D : ℕ} (ok : D ∈ dimensions L F L) : L-1 ≤ D := by
  obtain ⟨p,hp,hit⟩ := ok
  have low (s : ℕ) (hs : s∈F) : ∀ S ∈ orbit L s, (L:ℝ) ≤ energy p S := by
    intro S m
    simpa only [one_mul] using hit S (by rwa [mem_orbit.mp m])
  have uniform := tight_rows hL hp (low _ hj) (by simp [line,zero])
  have flat : Flat p j := fun S T a b =>
    (uniform S (mem_orbit.mpr a)).trans (uniform T (mem_orbit.mpr b)).symm
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have bound : correlation p ≤ 0 := by
    have t := average_bound hL valid hp hit i hi
    simp only [one_mul,line] at t
    by_contra! fail
    linarith [mul_neg_of_neg_of_pos neg fail]
  have jle := valid _ hj
  by_cases side : j=1 ∨ j=L-1
  · have four : L=4 := by
      unfold delta at zero
      have rel : ((L:ℝ)-1)*((L:ℝ)-4)=0 := by
        rcases side with e|e
        · rw [e] at zero
          norm_num at zero
          linarith
        · rw [e,Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one] at zero
          linarith
      have r := (mul_eq_zero.mp rel).resolve_left (by linarith)
      exact_mod_cast (show (L:ℝ)=4 by linarith)
    subst L
    have ile := valid _ hi
    have two : i=2 := by
      interval_cases i <;> first | rfl | norm_num [delta] at neg
    subst i
    have fl : Flat p 1 := by
      rcases side with rfl|rfl
      · exact flat
      · exact complement_singleton flat
    exact four_lower hp fl (by simpa using low 2 hi)
  · have ok : 2*j ≠ L := by
      intro e
      have t : (2:ℝ)*j=L := by exact_mod_cast e
      rw [delta,t] at zero
      linarith
    have inside : Interior L j := by
      have e : j ≠ 0 ∧ j ≠ L := by
        unfold delta at zero
        constructor <;> intro e <;> rw [e] at zero <;> push_cast at zero <;> nlinarith
      unfold Interior
      omega
    have g := shape_of_differences hL hp (fun a b c =>
      difference_zero hp flat inside (Or.inl ok) a b c)
    have add : AdditiveGram p (fun _ => correlation p/2) := by
      intro i j
      rw [g]
      split <;> ring
    simpa using additive_dimension add (fun i => by linarith)

private theorem weak_positive_dim (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    (pos : ∀ s∈F, 0 ≤ delta L s) :
    IsLeast (dimensions L F (value L F hF)) 1 := by
  obtain ⟨c,hc,le⟩ :=
    (guarantee_iff hL valid _ _).mp (unweighted_maximum hL valid hF).1
  refine ⟨collinear_attains ?_,fun _ h => dimensions_positive hL h⟩
  intro s hs
  have b := le s hs
  rw [one_mul] at b
  exact b.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc.2 (pos s hs)) _)

private theorem weak_negative_dim (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty)
    {i : ℕ} (hi : i∈F) (neg : delta L i < 0) (nonpos : ∀ j∈F, delta L j ≤ 0) :
    IsLeast (dimensions L F (value L F hF)) (L-1) := by
  obtain ⟨c,hc,le⟩ :=
    (guarantee_iff hL valid _ _).mp (unweighted_maximum hL valid hF).1
  constructor
  · apply simplex_attains hL
    intro s hs
    have b := le s hs
    rw [one_mul] at b
    exact b.trans (add_le_add_right (mul_le_mul_of_nonpos_left hc.1 (nonpos s hs)) _)
  · intro D ok
    obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_inf' hF (fun j => line L j (lower L))
    rcases (nonpos j hj).eq_or_lt with zero|strict
    · have e := (unweighted_maximum hL valid hF).unique
        (mixed_maximum hL valid hi hj neg.le zero.ge)
      rw [e] at ok
      exact critical_dimension hL valid hi hj neg zero ok
    · obtain ⟨p,hp,hit⟩ := ok
      have shape := subcritical_shape hL (valid _ hj) strict hp (by
        intro S mem
        have t := hit S (by rwa [mem_orbit.mp mem])
        rw [one_mul] at t
        rw [← eq]
        exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) t)
      simpa using simplex_dimension hL shape

/-- The minimum real dimension for every nonempty union of complete levels. -/
def minimumDimension (L : ℕ) (F : Finset ℕ) : ℕ := by
  classical
  exact if ∃ i∈F, delta L i < 0 then
    if ∃ j∈F, 0 < delta L j then strictDimension L F else L-1
  else 1

theorem all_dimensions (hL : 2 ≤ L) (valid : Valid L F) (hF : F.Nonempty) :
    IsLeast (dimensions L F (value L F hF)) (minimumDimension L F) := by
  classical
  unfold minimumDimension
  split
  next neg =>
    obtain ⟨i,hi,ni⟩ := neg
    split
    next pos =>
      obtain ⟨j,hj,pj⟩ := pos
      have e := (unweighted_maximum hL valid hF).unique
        (mixed_maximum hL valid hi hj ni.le pj.le)
      rw [e]
      exact strict_dimension hL valid ⟨i,hi,j,hj,ni,pj⟩
    next nonpos =>
      push Not at nonpos
      exact weak_negative_dim hL valid hF hi ni nonpos
  next pos =>
    push Not at pos
    exact weak_positive_dim hL valid hF pos

end JohnsonMix
end

#print axioms JohnsonMix.all_dimensions
