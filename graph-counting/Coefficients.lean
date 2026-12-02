import GraphCounts

namespace McKay

/-- The exact bivariate distribution, indexed by (edges, odd triples). -/
noncomputable def distribution (m : ℕ) : AddMonoidAlgebra ℕ (ℕ × ℕ) :=
  transfer (.single (1, 0) 1) (.single (0, 1) 1) (emptyCut m)

theorem distribution_coeff (m e t : ℕ) :
    (distribution m).coeff (e, t) =
      (Finset.univ.filter fun g : LabelledGraph m =>
        rawScore (emptyCut m) (decodeGraph g) = (e, t)).card := by
  classical
  unfold distribution
  rw [transfer_labelled]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro g _
  obtain ⟨a, b⟩ := rawScore (emptyCut m) (decodeGraph g)
  simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    Finsupp.single_apply, Prod.smul_mk, Prod.mk_add_mk]


/-- Look up an edge of the strict upper triangle. Only increasing pairs are queried below. -/
def upperBit {m : ℕ} (g : LabelledGraph m) (i j : Fin m) : Bool :=
  if h : i < j then g.2 i j h else false

/-- Statistics calculated directly from a graph's adjacency bits. -/
def labelledCounts {m : ℕ} (g : LabelledGraph m) : ℕ × ℕ :=
  ((∑ i, (g.1 i).toNat) + orderedPairs (fun i j => (upperBit g i j).toNat),
   orderedPairs (fun i j => (g.1 i ^^ g.1 j ^^ upperBit g i j).toNat) +
     orderedTriples (fun i j l =>
       (upperBit g i j ^^ upperBit g i l ^^ upperBit g j l).toNat))

private theorem pairs_congr {m : ℕ} {w z : Fin m → Fin m → ℕ}
    (h : ∀ i j, i < j → w i j = z i j) : orderedPairs w = orderedPairs z := by
  unfold orderedPairs
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem triples_congr {m : ℕ} {w z : Fin m → Fin m → Fin m → ℕ}
    (h : ∀ i j l, i < j → j < l → w i j l = z i j l) :
    orderedTriples w = orderedTriples z := by
  unfold orderedTriples
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp_all

theorem labelledCounts_eq {m : ℕ} (g : LabelledGraph m) :
    rawScore (emptyCut m) (decodeGraph g) = labelledCounts g := by
  have recovers := encode_decode g
  have root : flips (decodeGraph g) = g.1 := congrArg Prod.fst recovers
  have edges (i j : Fin m) (h : i < j) :
      historyEdge (decodeGraph g) i j = upperBit g i j := by
    have eq := congrFun (congrFun (congrFun (congrArg Prod.snd recovers) i) j) h
    simpa [upperBit, encodeGraph, h] using eq
  rw [score_labelled, root]
  unfold labelledCounts
  apply Prod.ext
  · apply congrArg _ (pairs_congr ?_)
    intro i j h
    rw [edges i j h]
  · apply congrArg₂ (· + ·)
    · apply pairs_congr
      intro i j h
      rw [edges i j h]
    · apply triples_congr
      intro i j l hij hjl
      rw [edges i j hij, edges i l (hij.trans hjl), edges j l hjl]

/-- The (e,t) coefficient is the number of labelled graphs with e original edges
and t three-element vertex subsets inducing an odd number of edges. -/
theorem count_labelled_graphs (m e t : ℕ) :
    (distribution m).coeff (e, t) =
      (Finset.univ.filter fun g : LabelledGraph m => labelledCounts g = (e, t)).card := by
  simpa only [labelledCounts_eq] using distribution_coeff m e t

end McKay
#print axioms McKay.distribution_coeff
#print axioms McKay.count_labelled_graphs
