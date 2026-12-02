import Mathlib

/-! A graph-theoretic separation lemma for the decorated tree reduction.
For every finite simple graph, sending a high-degree vertex to a low-degree
vertex necessarily destroys at least the difference of the degrees. -/

namespace TreeRipping
open Finset Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Source edges mapped to genuine edges by the vertex permutation. -/
def preservedEdges (π : Equiv.Perm V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => Sym2.map π e ∈ G.edgeFinset)

/-- Bacher's full ripping polynomial of a finite simple graph. -/
noncomputable def rippingPolynomial : ℤ[X] :=
  ∑ π : Equiv.Perm V, X^(preservedEdges G π).card

/-- The degree deficit of any individual vertex lower bounds the total
number of destroyed edges, including permutations that mix vertex roles. -/
theorem preserved_add_degree_le (π : Equiv.Perm V) (v : V) :
    (preservedEdges G π).card + G.degree v ≤ G.edgeFinset.card + G.degree (π v) := by
  let good := preservedEdges G π
  let I := G.incidenceFinset v
  have inc : I ⊆ G.edgeFinset := G.incidenceFinset_subset v
  have sub : good ⊆ G.edgeFinset := filter_subset ..
  have outside : good \ I ⊆ G.edgeFinset \ I := by
    intro e he
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have inside : (good ∩ I).card ≤ (G.incidenceFinset (π v)).card := by
    apply card_le_card_of_injOn (Sym2.map π) _ (Sym2.map.injective π.injective).injOn
    intro e he
    obtain ⟨hg,hi⟩ := mem_inter.mp he
    have img := (mem_filter.mp hg).2
    have vert : v∈e := by
      change e ∈ G.incidenceFinset v at hi
      rw [G.incidenceFinset_eq_filter] at hi
      exact (mem_filter.mp hi).2
    change Sym2.map π e ∈ G.incidenceFinset (π v)
    rw [G.incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨img,Sym2.mem_map.mpr ⟨v,vert,rfl⟩⟩
  have diff := card_le_card outside
  have g := card_sdiff_add_card_inter good I
  have all := card_sdiff_add_card_inter G.edgeFinset I
  rw [inter_eq_right.mpr inc] at all
  rw [G.card_incidenceFinset_eq_degree] at inside
  have iv : I.card = G.degree v := G.card_incidenceFinset_eq_degree v
  change good.card + G.degree v ≤ _
  omega

/-- In the decorated tree, any permutation contributing in the decoding
range carries every core vertex to a core vertex. -/
theorem core_preserved_of_high_score (C : Finset V) (π : Equiv.Perm V) (n D U L : ℕ)
    (hn : 0<n) (edgeBound : G.edgeFinset.card≤L+2*n-1) (gap : n*D+2*n<U)
    (coreDegrees : ∀ v∈C, U≤G.degree v) (leafDegrees : ∀ v∉C, G.degree v≤1)
    (high : L-n*D≤(preservedEdges G π).card) :
    ∀ v∈C, π v∈C := by
  intro v hv
  by_contra nh
  have e := preserved_add_degree_le G π v
  have c := coreDegrees v hv
  have l := leafDegrees (π v) nh
  omega

/-- Every high coefficient of the actual ripping polynomial may be computed
by restricting to core-preserving permutations. -/
theorem high_coeff_core_permutations (C : Finset V) (n D U L k : ℕ)
    (hn : 0<n) (edgeBound : G.edgeFinset.card≤L+2*n-1) (gap : n*D+2*n<U)
    (coreDegrees : ∀ v∈C, U≤G.degree v) (leafDegrees : ∀ v∉C, G.degree v≤1)
    (hk : L-n*D≤k) :
    (rippingPolynomial G).coeff k =
      (∑ π ∈ (univ : Finset (Equiv.Perm V)).filter (fun π => ∀ v∈C, π v∈C),
        (X:ℤ[X])^(preservedEdges G π).card).coeff k := by
  classical
  simp only [rippingPolynomial,finsetSum_coeff]
  symm
  apply sum_subset (filter_subset ..)
  intro π _ h
  have notcore : ¬∀ v∈C, π v∈C := by simpa using h
  have tiny : (preservedEdges G π).card<k := by
    by_contra! large
    exact notcore (core_preserved_of_high_score G C π n D U L hn edgeBound gap
      coreDegrees leafDegrees (hk.trans large))
  simp [coeff_X_pow,ne_of_gt tiny]

end TreeRipping

#print axioms TreeRipping.high_coeff_core_permutations
