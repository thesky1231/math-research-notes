import GraphSeparation

/-! Direct realization of the leaf-decoration construction as a finite
simple graph and coefficient separation for that graph. -/

namespace TreeRipping

open Finset Polynomial
variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- Attach each new pendant vertex to its unique prescribed parent. -/
def decorate (G : SimpleGraph V) (f : P → V) : SimpleGraph (V ⊕ P) where
  Adj
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr b => f b=i
    | .inr a, .inl j => f a=j
    | .inr _, .inr _ => False
  symm := ⟨by rintro (i|a) (j|b) h <;> first | exact G.symm.symm _ _ h | exact h⟩
  loopless := ⟨by rintro (v|a) <;> first | exact G.irrefl | exact id⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (f : P→V) :
    DecidableRel (decorate G f).Adj := by
  rintro (i|a) (j|b) <;> dsimp [decorate] <;> infer_instance

private theorem degree_sum {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w : W) :
    G.degree w = ∑ v : W, if G.Adj w v then 1 else 0 := by
  rw [←G.card_neighborSet_eq_degree,Fintype.card_subtype,Finset.sum_boole]
  rfl

theorem decorate_degree_parent (G : SimpleGraph V) [DecidableRel G.Adj] (f : P→V) (v : V) :
    (decorate G f).degree (.inl v) = G.degree v + Fintype.card {a : P // f a=v} := by
  rw [degree_sum,Fintype.sum_sum_type,degree_sum G,Fintype.card_subtype]
  simp only [Finset.sum_boole]
  rfl

theorem decorate_degree_leaf (G : SimpleGraph V) [DecidableRel G.Adj] (f : P→V) (v : P) :
    (decorate G f).degree (.inr v) = 1 := by
  rw [degree_sum,Fintype.sum_sum_type]
  change (∑ j : V, if f v=j then 1 else 0)+(∑ _ : P, if False then 1 else 0)=1
  simp

theorem decorate_edges (G : SimpleGraph V) [DecidableRel G.Adj] (f : P→V) :
    (decorate G f).edgeFinset.card = G.edgeFinset.card + Fintype.card P := by
  have h := (decorate G f).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [decorate_degree_parent,decorate_degree_leaf,sum_add_distrib,G.sum_degrees_eq_twice_card_edges,
    sum_const,card_univ,nsmul_eq_mul,mul_one,←Fintype.card_sigma] at h
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f)] at h
  change 2*G.edgeFinset.card+Fintype.card P+Fintype.card P=2*(decorate G f).edgeFinset.card at h
  omega

/-- Exact high coefficients for the actual leaf-decorated graph. The only
core assumptions are its edge count and the number of leaves attached to
each core vertex. -/
theorem decorated_high_coeff (G : SimpleGraph V) [DecidableRel G.Adj] (f : P→V)
    (n D U k : ℕ) (hn : 0<n) (edgeBound : G.edgeFinset.card ≤ 2*n-1)
    (gap : n*D+2*n<U) (groups : ∀ v : V, U≤Fintype.card {b : P // f b=v})
    (hk : Fintype.card P - n*D≤k) :
    (rippingPolynomial (decorate G f)).coeff k =
      (∑ π ∈ (univ : Finset (Equiv.Perm (V ⊕ P))).filter
        (fun π => ∀ v∈(univ : Finset V).image (Sum.inl : V→V⊕P),
          π v∈(univ : Finset V).image (Sum.inl : V→V⊕P)),
        (X:ℤ[X])^(preservedEdges (decorate G f) π).card).coeff k := by
  apply high_coeff_core_permutations (decorate G f) _ n D U (Fintype.card P) k hn _ gap _ _ hk
  · rw [decorate_edges]
    omega
  · rintro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    rw [decorate_degree_parent]
    exact (groups v).trans (Nat.le_add_left _ _)
  · rintro (v|b) h
    · exact False.elim (h (mem_image.mpr ⟨v,mem_univ v,rfl⟩))
    · rw [decorate_degree_leaf]

end TreeRipping

#print axioms TreeRipping.decorated_high_coeff
