import Mathlib
open Finset
namespace McKay

/-- With one distinguished root and r ordered nonroot vertices, the first vertex contributes
its root edge and its row to all later vertices. Each labelled graph has a unique history. -/
def History : ℕ → Type
  | 0 => Unit
  | r+1 => Bool × (Fin r → Bool) × History r

instance enums : (r : ℕ) → Fintype (History r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 => letI := enums r; inferInstanceAs (Fintype (Bool × (Fin r → Bool) × History r))

def flips : {r : ℕ} → History r → Fin r → Bool
  | 0,_ => Fin.elim0
  | _+1,g => Fin.cases g.1 (flips g.2.2)

/-- Transform the stored upper triangular edge rows between the raw and switched encoding. -/
def toggle : {r : ℕ} → History r → History r
  | 0, h => h
  | _+1, (x,row,t) => (x,fun j => row j ^^ x ^^ flips t j,toggle t)

private theorem flips_toggle {r : ℕ} (g : History r) : flips (toggle g)=flips g := by
  induction r with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    obtain ⟨x,row,t⟩ := g
    funext j; refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact congrFun (ih t) i

theorem toggle_twice {r : ℕ} (g : History r) : toggle (toggle g)=g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨x,row,t⟩ := g
    simp only [toggle,flips_toggle,ih]
    congr 2
    funext j
    cases x <;> cases row j <;> cases flips t j <;> rfl

def toggleEquiv (r : ℕ) : History r ≃ History r :=
  ⟨toggle,toggle,toggle_twice,toggle_twice⟩

abbrev Cut (k r : ℕ) := Fin k → Fin r → Bool

def appendRow {k r : ℕ} (c : Cut k (r+1)) (row : Fin r → Bool) : Cut (k+1) r :=
  Fin.cases row (fun i j => c i j.succ)

def rawCut {k r : ℕ} (c : Cut k r) (t : History r) : Cut k r :=
  fun i j => c i j ^^ flips t j

def edgeIncrement {k r : ℕ} (c : Cut k (r+1)) (x : Bool) : ℕ :=
  x.toNat + ∑ i, (c i 0 ^^ x).toNat

def oddIncrement {k r : ℕ} (c : Cut k (r+1)) (row : Fin r → Bool) : ℕ :=
  (∑ j, (row j).toNat) + ∑ i, ∑ j, (c i 0 ^^ c i j.succ ^^ row j).toNat

/-- Count raw edges and odd triples at the median nonroot vertex, without switching. -/
def rawScore : {k r : ℕ} → Cut k r → History r → ℕ × ℕ
  | _,0,_,_ => (0,0)
  | _,_+1,c,(x,row,t) =>
    (x.toNat+∑ i, (c i 0).toNat,
      (∑ j, (x ^^ flips t j ^^ row j).toNat) +
        ∑ i, ∑ j, (c i 0 ^^ c i j.succ ^^ row j).toNat) + rawScore (appendRow c row) t

/-- Per-history increments used by the compressed transfer algorithm. -/
def score : {k r : ℕ} → Cut k r → History r → ℕ × ℕ
  | _,0,_,_ => (0,0)
  | _,_+1,c,(x,row,t) =>
    (edgeIncrement c x,oddIncrement c row) + score (appendRow c (fun j => row j ^^ x)) t

private theorem raw_next {k r : ℕ} (c : Cut k (r+1)) (x : Bool) (row : Fin r → Bool)
    (t : History r) :
    appendRow (rawCut c (x,row,t)) (fun j => row j ^^ x ^^ flips t j) =
      rawCut (appendRow c (fun j => row j ^^ x)) t := by
  funext i j; refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem score_agrees {k r : ℕ} (c : Cut k r) (g : History r) :
    rawScore (rawCut c g) (toggle g)=score c g := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    obtain ⟨x,row,t⟩ := g
    simp only [toggle,rawScore,score,raw_next,ih,flips_toggle]
    congr 1
    apply Prod.ext
    · rfl
    · unfold oddIncrement
      dsimp only
      congr 1
      · apply sum_congr rfl; intro j _; cases x <;> cases row j <;> cases flips t j <;> rfl
      · apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        change ((c i 0 ^^ x) ^^ (c i j.succ ^^ flips t j) ^^ (row j ^^ x ^^ flips t j)).toNat = _
        cases x <;> cases c i 0 <;> cases c i j.succ <;> cases row j <;> cases flips t j <;> rfl

/-- Weight-generating transfer over the crossing bits. Evaluation in a polynomial
semiring retains the full simultaneous edge and odd-triple distribution. -/
def transfer {R : Type*} [CommSemiring R] (u v : R) : {k r : ℕ} → Cut k r → R
  | _,0,_ => 1
  | _,_+1,c => ∑ x : Bool, ∑ row, u^(edgeIncrement c x)*v^(oddIncrement c row)*
      transfer u v (appendRow c (fun j => row j ^^ x))

theorem transfer_eq {R : Type*} [CommSemiring R] (u v : R) {k r : ℕ} (c : Cut k r) :
    transfer u v c = ∑ g : History r, u^(score c g).1 * v^(score c g).2 := by
  induction r generalizing k with
  | zero =>
    change 1 = ∑ _ : Unit, u^0*v^0
    simp
  | succ r ih =>
    rw [transfer]
    change _ = ∑ g : Bool × (Fin r → Bool) × History r, _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro row _
    rw [ih,mul_sum]; apply sum_congr rfl; intro t _
    simp [score,pow_add]; ring

def emptyCut (r : ℕ) : Cut 0 r := fun i => Fin.elim0 i

theorem all_graphs {R : Type*} [CommSemiring R] (u v : R) (m : ℕ) :
    transfer u v (emptyCut m) =
      ∑ g : History m, u^(rawScore (emptyCut m) g).1 * v^(rawScore (emptyCut m) g).2 := by
  rw [transfer_eq]
  apply Fintype.sum_equiv (toggleEquiv m)
  intro g
  have he : rawCut (emptyCut m) g=emptyCut m := by funext i; exact Fin.elim0 i
  rw [←score_agrees (emptyCut m) g,he]
  rfl

end McKay
#print axioms McKay.all_graphs
