import JointBound

/-!
# Bounding the exceptional multiplier-digit pairs by a quotient complement

Let T be any set of nonzero exceptions to quotient coverage, with 0 added.
Every missing digit pair projects to T in all N directions. Distinct pairs
can have matching projections in at most one direction.
-/
noncomputable section
open Finset ZMod Nat

namespace SquareProjection
variable {p : ℕ} [Fact p.Prime]

lemma packing {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (P : Finset α) (T : Finset β) (I : Finset ι) (f : ι → α → β)
    (inside : ∀ i ∈ I, ∀ a ∈ P, f i a ∈ T)
    (separate : ∀ a ∈ P, ∀ b ∈ P, a≠b →
      ∀ i ∈ I, ∀ j ∈ I, f i a=f i b → f j a=f j b → i=j) :
    (I.card-T.card)*P.card ≤ (I.card-1)*T.card := by
  let w := fun i z a => if f i a = z then (1:ℕ) else 0
  let r := fun i z => ∑ a ∈ P, w i z a
  have projection (i : ι) (hi : i∈I) :
      P.card^2 ≤ T.card * ∑ z ∈ T, r i z ^ 2 := by
    have first : ∑ z ∈ T, r i z = P.card := by
      unfold r w
      rw [sum_comm]
      conv_rhs => rw [card_eq_sum_ones]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_ite_eq,if_pos (inside i hi a ha)]
    have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) (r i)
    simpa only [one_mul,one_pow,← card_eq_sum_ones,first] using h
  have kernel (i : ι) (hi : i∈I) :
      (∑ z ∈ T, r i z ^ 2) = ∑ a ∈ P, ∑ b ∈ P, if f i a = f i b then 1 else 0 := by
    unfold r
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    unfold w
    simp_rw [ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,if_pos (inside i hi a ha)]
    split_ifs <;> grind
  have upper : (∑ i ∈ I, ∑ z ∈ T, r i z ^ 2) ≤ P.card * (I.card+(P.card-1)) := by
    have eq : (∑ i ∈ I, ∑ z ∈ T, r i z ^ 2) =
        ∑ i ∈ I, ∑ a ∈ P, ∑ b ∈ P, if f i a=f i b then (1:ℕ) else 0 := sum_congr rfl kernel
    rw [eq,sum_comm]
    calc
      _ ≤ ∑ _ ∈ P, (I.card+(P.card-1)) := by
        refine sum_le_sum fun a ha => ?_
        rw [sum_comm]
        calc
          _ ≤ ∑ b ∈ P, (if a=b then I.card else 1) := by
            refine sum_le_sum fun b hb => ?_
            by_cases same : a=b
            · subst b
              simp
            rw [if_neg same,←sum_filter,←card_eq_sum_ones,Finset.card_le_one]
            intro i hi j hj
            exact separate a ha b hb same i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
              (mem_filter.mp hi).2 (mem_filter.mp hj).2
          _ = I.card+(P.card-1) := by
            rw [←add_sum_erase _ _ ha,if_pos rfl]
            congr 1
            calc
              _ = ∑ _ ∈ P.erase a, (1:ℕ) := by
                refine sum_congr rfl fun b hb => ?_
                rw [if_neg (Ne.symm (mem_erase.mp hb).1)]
              _ = _ := by rw [←card_eq_sum_ones,card_erase_of_mem ha]
      _ = _ := by rw [sum_const,smul_eq_mul]
  have lower := sum_le_sum (s:=I) projection
  rw [sum_const, smul_eq_mul, ←mul_sum] at lower
  by_cases clear : P.card=0
  · simp [clear]
  have mult : I.card*P.card ≤ T.card*(I.card+(P.card-1)) := by
    apply (Nat.le_of_mul_le_mul_right · (Nat.pos_of_ne_zero clear))
    calc
      _ = I.card*P.card^2 := by ring
      _ ≤ _ := lower.trans (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  by_cases hi : I.card≤T.card
  · simp [Nat.sub_eq_zero_of_le hi]
  have h1 : I.card-1+1=I.card := by omega
  have h2 : I.card-T.card+T.card=I.card := by omega
  have h3 : P.card-1+1=P.card := by omega
  nlinarith [congrArg (fun n : ℕ => n*T.card) h1,congrArg (fun n : ℕ => n*P.card) h2,
    congrArg (fun n : ℕ => n*T.card) h3]

def dataPairs (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  (SquareResidues.omitted (p^2)).image fun r =>
    ((centralBinom (r%p):ZMod p), (↑(r/p:ℕ):ZMod p))

def proj (d : ℕ) (q : ZMod p × ZMod p) := ((d:ZMod p)-q.2)/((d.centralBinom:ZMod p)*q.1)

lemma data_point {u : ZMod p × ZMod p} (hu : u ∈ dataPairs p) : u.1≠0 := by
  obtain ⟨r,h,rfl⟩ := mem_image.mp hu
  exact SquareSigns.central_unit (SquarePlane.absent_digits h).1

lemma project_inj {u v : ZMod p × ZMod p} (hu : u ∈ dataPairs p) (hv : v ∈ dataPairs p)
    (hne : u≠v) {i j : ℕ} (hi : 2*i < p) (hj : 2*j < p)
    (a : proj i u = proj i v) (b : proj j u = proj j v) : i=j := by
  have rel (k : ℕ) (hk : 2*k<p) (eq : proj k u=proj k v) :
      ((k:ZMod p)-u.2)*v.1=((k:ZMod p)-v.2)*u.1 := by
    have nc := SquareSigns.central_unit (p:=p) hk
    have f := (div_eq_div_iff (mul_ne_zero nc (data_point hu)) (mul_ne_zero nc (data_point hv))).mp eq
    apply mul_left_cancel₀ nc
    linear_combination f
  have aa := rel i hi a
  have bb := rel j hj b
  by_contra ne
  have d := sub_ne_zero.mpr (SquareSigns.cast_neq (p:=p) (by omega : i<p) (by omega : j<p) ne)
  have e : v.1=u.1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show ((i:ZMod p)-j)*(v.1-u.1)=0 by linear_combination aa-bb)).resolve_left d
  rw [e] at aa
  exact hne (Prod.ext e.symm (sub_right_inj.mp (mul_right_cancel₀ (data_point hu) aa)))

theorem projected_bound (T : Finset (ZMod p)) (zero : 0 ∈ T)
    (cover : ∀ z : ZMod p, z≠0 → z∉T →
      ∃ b j : ℕ, 2*b+1<p ∧ 2*j+1<p ∧ SquareSigns.W p b = z * SquareSigns.W p j) :
    ((p+1)/2-T.card)*(dataPairs p).card ≤ ((p+1)/2-1)*T.card := by
  classical
  let I := Finset.range ((p+1)/2)
  have low (i : ℕ) (hi : i∈I) : 2*i < p := by
    have := mem_range.mp hi
    omega
  have maps (d : ℕ) (hd : d∈I) (u : ZMod p × ZMod p) (hu : u∈dataPairs p) :
      proj d u ∈ T := by
    by_contra no
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,miss,_⟩ := SquarePlane.absent_digits hr
    let x := r%p
    let y := (↑(r/p:ℕ):ZMod p)
    obtain ⟨b,j,hb,hj,eq⟩ := cover _ (by intro h; exact no (h.symm ▸ zero)) no
    have c := mul_ne_zero (SquareSigns.central_unit (p:=p) (low d hd)) (SquareSigns.central_unit hx)
    apply (mem_filter.mp miss).2
    apply SquareResidues.ratio_hit (j:=j) (b:=b) (d:=d) Fact.out hx y.val_lt (low d hd) hb hj
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    change (↑(SquareResidues.U b) : ZMod p) =
      (((d:ZMod p)-y)/(↑(centralBinom d)*centralBinom x))*↑(SquareResidues.U j) at eq
    rw [eq,mul_right_comm _ (↑(SquareResidues.U j):ZMod p)
      ((centralBinom d:ZMod p)*centralBinom x),div_mul_cancel₀ _ c]
    unfold y
    ring
  have h := packing (dataPairs p) T I proj maps
    (fun _ hu _ hv ne _ hi _ hj a b => project_inj hu hv ne (low _ hi) (low _ hj) a b)
  rw [show I.card=(p+1)/2 by exact card_range _] at h
  exact h

end SquareProjection
