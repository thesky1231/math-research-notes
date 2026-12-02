import FrontierDecision
open Finset
namespace McKay

/-- The adjacency bit between two nonroot vertices in increasing order. -/
def historyEdge : {r : ℕ} → History r → Fin r → Fin r → Bool
  | 0, _, i, _ => Fin.elim0 i
  | _+1, (_, row, t), i, j =>
    Fin.cases (Fin.cases false row j) (fun a => Fin.cases false (historyEdge t a) j) i

/-- Sum over the increasing pairs of nonroot labels. -/
def orderedPairs {r : ℕ} (w : Fin r → Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then w i j else 0

/-- Sum over the increasing triples of nonroot labels. -/
def orderedTriples {r : ℕ} (w : Fin r → Fin r → Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then w i j l else 0

theorem pairs_succ {r : ℕ} (w : Fin (r+1) → Fin (r+1) → ℕ) :
    orderedPairs w =
      (∑ j : Fin r, w 0 j.succ) + orderedPairs (fun i j => w i.succ j.succ) := by
  unfold orderedPairs
  rw [Fin.sum_univ_succ]
  congr 1 <;> simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

theorem triples_succ {r : ℕ} (w : Fin (r+1) → Fin (r+1) → Fin (r+1) → ℕ) :
    orderedTriples w =
      orderedPairs (fun j l => w 0 j.succ l.succ) +
        orderedTriples (fun i j l => w i.succ j.succ l.succ) := by
  unfold orderedTriples orderedPairs
  rw [Fin.sum_univ_succ]
  congr 1 <;> simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

/-- Edge and triple statistics read directly from the root bits and the ordered adjacency.
Only edges with a remaining endpoint and nonroot triples with at least two remaining
endpoints are included. All previous vertices are represented by the rows of the cut. -/
def graphScore {k r : ℕ} (c : Cut k r) (g : History r) : ℕ × ℕ :=
  ((∑ i, (flips g i).toNat) +
    (∑ a, ∑ i, (c a i).toNat) +
    orderedPairs (fun i j => (historyEdge g i j).toNat),
    orderedPairs (fun i j => (flips g i ^^ flips g j ^^ historyEdge g i j).toNat) +
    (∑ a, orderedPairs (fun i j => (c a i ^^ c a j ^^ historyEdge g i j).toNat)) +
    orderedTriples (fun i j l =>
      (historyEdge g i j ^^ historyEdge g i l ^^ historyEdge g j l).toNat))

theorem rawScore_eq_graphScore {k r : ℕ} (c : Cut k r) (g : History r) :
    rawScore c g = graphScore c g := by
  induction r generalizing k with
  | zero => simp [rawScore, graphScore, orderedPairs, orderedTriples]
  | succ r ih =>
    obtain ⟨x,row,t⟩ := g
    rw [rawScore, ih]
    unfold graphScore
    apply Prod.ext
    · simp only [Prod.fst_add]
      rw [Fin.sum_univ_succ (f := fun i => (@flips (r+1) (x,row,t) i).toNat), pairs_succ]
      rw [Fin.sum_univ_succ (f := fun a => ∑ i, (appendRow c row a i).toNat)]
      simp only [flips, Fin.cases_zero, Fin.cases_succ, historyEdge, appendRow]
      simp_rw [show ∀ a : Fin k, (∑ i : Fin (r+1), (c a i).toNat) =
        (c a 0).toNat + ∑ i : Fin r, (c a i.succ).toNat from fun a => Fin.sum_univ_succ _]
      simp only [sum_add_distrib]
      ac_rfl
    · simp only [Prod.snd_add]
      rw [pairs_succ, triples_succ]
      simp_rw [show ∀ a : Fin k, orderedPairs (fun i j => (c a i ^^ c a j ^^
        @historyEdge (r+1) (x,row,t) i j).toNat) =
        (∑ j : Fin r, (c a 0 ^^ c a j.succ ^^ row j).toNat) +
        orderedPairs (fun i j => (c a i.succ ^^ c a j.succ ^^ historyEdge t i j).toNat)
        from fun a => pairs_succ _]
      rw [Fin.sum_univ_succ (f := fun a => orderedPairs
        (fun i j => (appendRow c row a i ^^ appendRow c row a j ^^ historyEdge t i j).toNat))]
      simp only [flips, Fin.cases_zero, Fin.cases_succ, historyEdge, appendRow, sum_add_distrib]
      ac_rfl

/-- On the empty cut, each root edge and each increasing nonroot pair contributes
one edge bit. Odd triples separately consist of rooted pairs and nonroot triples. -/
theorem score_labelled {m : ℕ} (g : History m) :
    rawScore (emptyCut m) g =
      ((∑ i, (flips g i).toNat) + orderedPairs (fun i j => (historyEdge g i j).toNat),
       orderedPairs (fun i j => (flips g i ^^ flips g j ^^ historyEdge g i j).toNat) +
         orderedTriples (fun i j l =>
           (historyEdge g i j ^^ historyEdge g i l ^^ historyEdge g j l).toNat)) := by
  rw [rawScore_eq_graphScore]
  simp [graphScore]


/-- All labelled undirected simple graphs on the rooted vertex set. The first field
records the root edges, and the second field records the strict upper triangle. -/
abbrev LabelledGraph (m : ℕ) :=
  (Fin m → Bool) × (∀ i j : Fin m, i < j → Bool)

def encodeGraph {m : ℕ} (g : History m) : LabelledGraph m :=
  (flips g, fun i j _ => historyEdge g i j)

def decodeGraph : {m : ℕ} → LabelledGraph m → History m
  | 0, _ => ()
  | r+1, (x, edges) =>
      (x 0, fun j => edges 0 j.succ (by change 0 < j.val + 1; omega),
        decodeGraph ((fun j => x j.succ),
          fun i j h => edges i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)))

theorem decode_encode {m : ℕ} (g : History m) : decodeGraph (encodeGraph g) = g := by
  induction m with
  | zero => exact Subsingleton.elim () g
  | succ r ih =>
    obtain ⟨x,row,t⟩ := g
    change (x, row, decodeGraph (encodeGraph t)) = (x,row,t)
    rw [ih]

theorem encode_decode {m : ℕ} (g : LabelledGraph m) : encodeGraph (decodeGraph g) = g := by
  induction m with
  | zero =>
    obtain ⟨x,edges⟩ := g
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  | succ r ih =>
    obtain ⟨x,edges⟩ := g
    let tail : LabelledGraph r :=
      ((fun j => x j.succ), fun i j h => edges i.succ j.succ (Fin.succ_lt_succ_iff.mpr h))
    have ht := ih tail
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun (congrArg Prod.fst ht) j
    · funext i j h
      revert h
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro h; rfl
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · intro h
        exact congrFun (congrFun (congrFun (congrArg Prod.snd ht) a) b)
          (Fin.succ_lt_succ_iff.mp h)

def historyGraphEquiv (m : ℕ) : History m ≃ LabelledGraph m :=
  ⟨encodeGraph, decodeGraph, decode_encode, encode_decode⟩

noncomputable instance finiteLabelledGraph (m : ℕ) : Fintype (LabelledGraph m) :=
  Fintype.ofEquiv (History m) (historyGraphEquiv m)

/-- The transfer sums once over each labelled graph in strict-upper-triangle encoding. -/
theorem transfer_labelled {R : Type*} [CommSemiring R] (u v : R) (m : ℕ) :
    transfer u v (emptyCut m) =
      ∑ g : LabelledGraph m,
        u^(rawScore (emptyCut m) (decodeGraph g)).1 *
          v^(rawScore (emptyCut m) (decodeGraph g)).2 := by
  classical
  rw [all_graphs]
  apply Fintype.sum_equiv (historyGraphEquiv m)
  intro g
  change _ = u^(rawScore (emptyCut m) (decodeGraph (encodeGraph g))).1 *
    v^(rawScore (emptyCut m) (decodeGraph (encodeGraph g))).2
  rw [decode_encode]
end McKay
#print axioms McKay.transfer_labelled
#print axioms McKay.score_labelled
#print axioms McKay.historyGraphEquiv