import GraphSeparation

/-! Reversing the two sides of a tree joined by a single bridge. -/

namespace TreeRipping.Swap
open Finset Polynomial
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Edge overlap for two possibly different vertex types. -/
def common (A : SimpleGraph V) (B : SimpleGraph W) (e : V≃W) : SimpleGraph V := A ⊓ B.comap e

instance (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (e : V≃W) : DecidableRel (common A B e).Adj := by intro i j; dsimp [common]; infer_instance

def score (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (e : V≃W) : ℕ := (common A B e).edgeFinset.card

private def oriented (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (e : V≃W) : ℕ := ∑ i, ∑ j, if A.Adj i j ∧ B.Adj (e i) (e j) then 1 else 0

omit [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem oriented_eq (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W)
    [DecidableRel B.Adj] (e : V≃W) : oriented A B e = 2*score A B e := by
  rw [score,←SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  rw [←SimpleGraph.card_neighborSet_eq_degree,Fintype.card_subtype,Finset.sum_boole]
  rfl

omit [DecidableEq V] [DecidableEq W] in
/-- Taking the inverse bijection preserves the number of common edges. -/
theorem score_symm (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W)
    [DecidableRel B.Adj] (e : V≃W) : score A B e = score B A e.symm := by
  have or : oriented A B e=oriented B A e.symm := by
    unfold oriented
    rw [←e.sum_comp (fun i => ∑ j, if B.Adj i j ∧ A.Adj (e.symm i) (e.symm j) then 1 else 0)]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp (fun j => if B.Adj (e i) j ∧ A.Adj (e.symm (e i)) (e.symm j) then 1 else 0)]
    simp [and_comm]
  rw [oriented_eq,oriented_eq] at or
  omega

/-- The two input graphs joined by the one edge between a and b. -/
def joined (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W) : SimpleGraph (V⊕W) where
  Adj
    | .inl i, .inl j => A.Adj i j
    | .inr i, .inr j => B.Adj i j
    | .inl i, .inr j => i=a ∧ j=b
    | .inr j, .inl i => i=a ∧ j=b
  symm := ⟨by rintro (i|i) (j|j) h <;> first | exact A.symm.symm _ _ h | exact B.symm.symm _ _ h | exact h⟩
  loopless := ⟨by rintro (i|i) <;> first | exact A.irrefl | exact B.irrefl⟩

instance (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (a : V) (b : W) : DecidableRel (joined A B a b).Adj := by
  rintro (i|i) (j|j) <;> dsimp [joined] <;> infer_instance

/-- The two off-diagonal restrictions are independent bijections. -/
def interchange (e : V≃W) (f : W≃V) : Equiv.Perm (V⊕W) :=
  (Equiv.sumCongr e f).trans (Equiv.sumComm W V)

private theorem cross_count (a : V) (b : W) (e : V≃W) (f : W≃V) :
    (∑ i : V, ∑ j : W,
      if (i=a ∧ j=b) ∧ (f j=a ∧ e i=b) then 1 else 0) =
      if e a=b ∧ f b=a then 1 else 0 := by
  have aux (i : V) (j : W) :
      (if (i=a ∧ j=b) ∧ (f j=a ∧ e i=b) then 1 else 0) =
      (if i=a then (if j=b then (if e a=b ∧ f b=a then 1 else 0) else 0) else 0) := by
    by_cases hi : i=a <;> by_cases hj : j=b <;> simp [hi,hj,and_comm]
  simp_rw [aux]
  simp [Finset.sum_ite_irrel]

/-- Exact count for an actual swapping permutation of the joined graph. -/
theorem score_interchange (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W)
    [DecidableRel B.Adj] (a : V) (b : W) (e : V≃W) (f : W≃V) :
    score (joined A B a b) (joined A B a b) (interchange e f) =
      score A B e + score B A f + (if e a=b ∧ f b=a then 1 else 0) := by
  let x : ℕ := if e a=b ∧ f b=a then 1 else 0
  have key : oriented (joined A B a b) (joined A B a b) (interchange e f) =
      oriented A B e + oriented B A f + 2*x := by
    unfold oriented
    simp only [Fintype.sum_sum_type,Finset.sum_add_distrib]
    change ((∑ i,∑ j, if A.Adj i j ∧ B.Adj (e i) (e j) then 1 else 0) +
      (∑ j:W,∑ i:V, if (i=a∧j=b) ∧ (f j=a∧e i=b) then 1 else 0)) +
      ((∑ i:V,∑ j:W, if (i=a∧j=b) ∧ (f j=a∧e i=b) then 1 else 0) +
      (∑ i,∑ j,if B.Adj i j ∧ A.Adj (f i) (f j) then 1 else 0))=_
    rw [sum_comm (s := (univ : Finset W)) (t := (univ : Finset V)),cross_count]
    dsimp [x]
    omega
  rw [oriented_eq,oriented_eq,oriented_eq] at key
  change _=score A B e+score B A f+x
  omega

theorem score_self_eq_preserved {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (p : Equiv.Perm X) :
    score G G p = (preservedEdges G p).card := by
  unfold score
  congr 1
  ext z
  induction z using Sym2.inductionOn with
  | _ i j =>
    simp only [preservedEdges,Finset.mem_filter,SimpleGraph.mem_edgeFinset,Sym2.map_mk]
    rfl

/-- Maximum internal overlap of A with B over genuine vertex bijections. -/
def optimum (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj] : ℕ :=
  (univ : Finset (V≃W)).sup (score A B)

/-- Maximum score in the all-swapped crossing class of the joined graph. -/
def swapOptimum (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (a : V) (b : W) : ℕ :=
  (univ : Finset ((V≃W)×(W≃V))).sup (fun p => (preservedEdges (joined A B a b) (interchange p.1 p.2)).card)

theorem swapOptimum_bounds (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W)
    [DecidableRel B.Adj] (a : V) (b : W) (sameOrder : V≃W) :
    2*optimum A B ≤ swapOptimum A B a b ∧ swapOptimum A B a b ≤ 2*optimum A B+1 := by
  classical
  let _ : Nonempty (V≃W) := ⟨sameOrder⟩
  have ent (e : V≃W) : score A B e≤optimum A B := le_sup (f := score A B) (mem_univ e)
  obtain ⟨e,_,he⟩ := exists_mem_eq_sup (s := (univ : Finset (V≃W))) (f := score A B) univ_nonempty
  have top : score A B e=optimum A B := he.symm
  constructor
  · have ht := le_sup (f:=fun p : (V≃W)×(W≃V) =>
        (preservedEdges (joined A B a b) (interchange p.1 p.2)).card) (mem_univ (e,e.symm))
    change (preservedEdges (joined A B a b) (interchange e e.symm)).card ≤ swapOptimum A B a b at ht
    rw [←score_self_eq_preserved,score_interchange,←score_symm A B e,top] at ht
    omega
  · apply Finset.sup_le
    rintro ⟨e,f⟩ _
    rw [←score_self_eq_preserved,score_interchange]
    have h₁ := ent e
    have h₂ := ent f.symm
    rw [score_symm] at h₂
    simp only [Equiv.symm_symm] at h₂
    dsimp only [Prod.fst,Prod.snd]
    split_ifs <;> omega

theorem swapOptimum_div_two (A : SimpleGraph V) [DecidableRel A.Adj] (B : SimpleGraph W)
    [DecidableRel B.Adj] (a : V) (b : W) (sameOrder : V≃W) :
    swapOptimum A B a b / 2 = optimum A B := by
  obtain ⟨lo,hi⟩ := swapOptimum_bounds A B a b sameOrder
  omega


/-- Every vertex goes to the opposite side of the bridge. -/
def Exchanges (p : Equiv.Perm (V⊕W)) : Prop :=
  (∀ v : V, ∃ w : W, p (.inl v)=.inr w) ∧ (∀ w : W, ∃ v : V, p (.inr w)=.inl v)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem exchanges_interchange (e : V≃W) (f : W≃V) : Exchanges (interchange e f) :=
  ⟨fun v => ⟨e v,rfl⟩,fun w => ⟨f w,rfl⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The exchanging permutations are exactly those constructed from two
independent bijections in opposite directions. -/
theorem exchanges_iff (p : Equiv.Perm (V⊕W)) : Exchanges p ↔
    ∃ (e : V≃W) (f : W≃V), p=interchange e f := by
  constructor
  · rintro ⟨h₁,h₂⟩
    choose e he using h₁
    choose f hf using h₂
    have ei : Function.Injective e := by
      intro v w h
      exact Sum.inl.inj (p.injective ((he v).trans ((congrArg Sum.inr h).trans (he w).symm)))
    have fi : Function.Injective f := by
      intro v w h
      exact Sum.inr.inj (p.injective ((hf v).trans ((congrArg Sum.inl h).trans (hf w).symm)))
    have es : Function.Surjective e := by
      intro w
      obtain ⟨v|b,h⟩ := p.surjective (.inr w)
      · exact ⟨v,Sum.inr.inj ((he v).symm.trans h)⟩
      · rw [hf] at h; contradiction
    have fs : Function.Surjective f := by
      intro v
      obtain ⟨a|w,h⟩ := p.surjective (.inl v)
      · rw [he] at h; contradiction
      · exact ⟨w,Sum.inl.inj ((hf w).symm.trans h)⟩
    refine ⟨Equiv.ofBijective e ⟨ei,es⟩,Equiv.ofBijective f ⟨fi,fs⟩,?_⟩
    ext (v|w)
    · exact he v
    · exact hf w
  · rintro ⟨e,f,rfl⟩
    exact exchanges_interchange e f

/-- The actual polynomial over all permutations that exchange the two
input vertex sets, counting the genuine preserved edges of the joined graph. -/
noncomputable def exchangePolynomial (A : SimpleGraph V) [DecidableRel A.Adj]
    (B : SimpleGraph W) [DecidableRel B.Adj] (a : V) (b : W) : ℕ[X] := by
  classical
  exact ∑ p ∈ (univ : Finset (Equiv.Perm (V⊕W))).filter Exchanges,
    Polynomial.X^(preservedEdges (joined A B a b) p).card

set_option maxHeartbeats 900000 in
/-- The degree of the full crossing class recovers the optimum of the
original two-graph edge-overlap problem exactly by integer division. -/
theorem exchangePolynomial_degree_div_two (A : SimpleGraph V) [DecidableRel A.Adj]
    (B : SimpleGraph W) [DecidableRel B.Adj] (a : V) (b : W) (sameOrder : V≃W) :
    (exchangePolynomial A B a b).natDegree / 2 = optimum A B := by
  classical
  let _ : Nonempty ((V≃W)×(W≃V)) := ⟨sameOrder,sameOrder.symm⟩
  let S := (univ : Finset (Equiv.Perm (V⊕W))).filter Exchanges
  let C := fun p => (preservedEdges (joined A B a b) p).card
  let T : Finset ((V≃W)×(W≃V)) := univ
  let Z := fun g : (V≃W)×(W≃V) => C (interchange g.1 g.2)
  have upper (p : Equiv.Perm (V⊕W)) (h : p∈S) : C p ≤ swapOptimum A B a b := by
    obtain ⟨e,f,rfl⟩ := (exchanges_iff p).mp (mem_filter.mp h).2
    change Z (e,f) ≤ T.sup Z
    exact Finset.le_sup (s:=T) (f:=Z) (b:=(e,f)) (mem_univ _)
  obtain ⟨⟨e,f⟩,_,he⟩ := exists_mem_eq_sup (s:=(univ : Finset ((V≃W)×(W≃V))))
    (f:=fun g => C (interchange g.1 g.2)) univ_nonempty
  have top : C (interchange e f)=swapOptimum A B a b := he.symm
  have mem : interchange e f ∈ S := mem_filter.mpr ⟨mem_univ _,exchanges_interchange e f⟩
  have deg : (exchangePolynomial A B a b).natDegree=swapOptimum A B a b := by
    apply le_antisymm
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro p hp
      simpa [C] using upper p hp
    · apply Polynomial.le_natDegree_of_ne_zero
      change (∑ p∈S, (Polynomial.X : ℕ[X])^C p).coeff (swapOptimum A B a b)≠0
      simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow]
      apply Nat.ne_of_gt
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,mem,by simp [top]⟩
  rw [deg,swapOptimum_div_two A B a b sameOrder]
end TreeRipping.Swap
#print axioms TreeRipping.Swap.swapOptimum_div_two

#print axioms TreeRipping.Swap.exchangePolynomial_degree_div_two
