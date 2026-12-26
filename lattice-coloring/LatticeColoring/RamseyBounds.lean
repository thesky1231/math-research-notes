import LatticeColoring.BinGeometry

/-!
# Finite palettes on the lattice

A shifted parabola of polynomial diameter supplies an explicit finite
obstruction to using only the first k bins.  Every nonzero lattice
similarity preserves the obstruction.  The last argument turns the
obstruction into a bound for the next occurrence of any specified bin.
-/

namespace HamiltonBins
open OMA.S_oeis_a382518 Finset

/-- The usual elementary upper bound on a multicolour triangle-free clique. -/
def triangleBudget : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (n+1) * triangleBudget n

lemma triangleBudget_pos (k : ℕ) : 0 < triangleBudget k := by
  cases k <;> simp [triangleBudget]

/-- Edges are ordered by their smaller endpoint. -/
theorem palette_bound (c : ℕ → ℕ → ℕ) (s colors : Finset ℕ)
    (color : ∀ i ∈ s, ∀ j ∈ s, i < j → c i j ∈ colors)
    (free : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      c i j = c i k → c i j ≠ c j k) :
    s.card ≤ triangleBudget colors.card := by
  suffices aux : ∀ n : ℕ, ∀ (t p : Finset ℕ), p.card = n → t ⊆ s →
      (∀ i ∈ t, ∀ j ∈ t, i < j → c i j ∈ p) → t.card ≤ triangleBudget n from
    aux _ s colors rfl (Subset.refl _) color
  intro n
  induction n with
  | zero =>
    intro t p hp _ hc
    have he : p = ∅ := card_eq_zero.mp hp
    rw [triangleBudget]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases lt_trichotomy x y with hl|heq|hl
    · simpa [he] using hc x hx y hy hl
    · exact heq
    · simpa [he] using hc y hy x hx hl
  | succ n ih =>
    intro t p hp ht hc
    rcases t.eq_empty_or_nonempty with he|hn
    · simp [he]
    let v := t.min' hn
    have hv : v ∈ t := t.min'_mem hn
    let part := fun a => t.filter (fun j => v < j ∧ c v j = a)
    have small (a : ℕ) (ha : a ∈ p) : (part a).card ≤ triangleBudget n := by
      apply ih (part a) (p.erase a) (by rw [card_erase_of_mem ha, hp]; omega)
        (Subset.trans (filter_subset _ _) ht)
      intro i hi j hj ij
      obtain ⟨it,vi,ci⟩ := mem_filter.mp hi
      obtain ⟨jt,_,cj⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨fun e => free v (ht hv) i (ht it) j (ht jt) vi ij
        (ci.trans cj.symm) (ci.trans e.symm), hc i it j jt ij⟩
    have cover : t.erase v ⊆ p.biUnion part := by
      intro j hj
      obtain ⟨ne,jt⟩ := mem_erase.mp hj
      have vj : v < j := lt_of_le_of_ne (t.min'_le j jt) ne.symm
      exact mem_biUnion.mpr ⟨c v j,hc v hv j jt vj, mem_filter.mpr ⟨jt,vj,rfl⟩⟩
    calc
      t.card = 1 + (t.erase v).card := by
        rw [card_erase_of_mem hv]; have := card_pos.mpr hn; omega
      _ ≤ 1 + ∑ a ∈ p, (part a).card :=
        Nat.add_le_add_left ((card_le_card cover).trans card_biUnion_le) 1
      _ ≤ 1 + ∑ _a ∈ p, triangleBudget n := Nat.add_le_add_left (sum_le_sum small) 1
      _ = triangleBudget (n+1) := by simp [hp, triangleBudget]

/-- Difference vector from the i-th to the j-th point of the parabola. -/
def parabolaRise (m i j : ℕ) : ℤ :=
  ((j : ℤ) - i) * ((m : ℤ)^2 + 1 + i + j)

def parabolaNorm (m i j : ℕ) : ℕ := sq ((j : ℤ) - i) (parabolaRise m i j)

def diameterBound (m : ℕ) : ℕ := m^2 + (m * (m+1)^2)^2

lemma parabola_bounds {m i j : ℕ} (ij : i < j) (jm : j ≤ m) :
    0 < parabolaNorm m i j ∧ parabolaNorm m i j ≤ diameterBound m := by
  have a : (0 : ℤ) < j - (i : ℤ) := by omega
  have b : (j : ℤ) - i ≤ m := by omega
  have p : 0 < parabolaRise m i j := by unfold parabolaRise; positivity
  have q : parabolaRise m i j ≤ (m : ℤ)*(m+1)^2 := by
    unfold parabolaRise
    apply mul_le_mul b _ (by positivity) (by positivity)
    nlinarith
  have low := sq_cast ((j : ℤ)-i) (parabolaRise m i j)
  have high : (diameterBound m : ℤ) = (m:ℤ)^2 + ((m:ℤ)*(m+1)^2)^2 := by
    simp [diameterBound]
  constructor
  · have : 0 < ((j:ℤ)-i)^2 + (parabolaRise m i j)^2 := by positivity
    unfold parabolaNorm; omega
  · unfold parabolaNorm
    have := add_le_add (pow_le_pow_left₀ a.le b 2) (pow_le_pow_left₀ p.le q 2)
    omega

private lemma sq_strict {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ac : a ≤ c) (bd : b < d) : sq a b < sq c d := by
  have := add_lt_add_of_le_of_lt (pow_le_pow_left₀ ha ac 2)
    (pow_lt_pow_left₀ bd hb (show (2:ℕ) ≠ 0 by decide))
  rw [← sq_cast, ← sq_cast] at this
  exact_mod_cast this

/-- The vertical gap grows with the horizontal gap, with ties broken by position. -/
lemma parabola_triangle {m i j k : ℕ} (ij : i < j) (jk : j < k) (km : k ≤ m) :
    triangle (parabolaNorm m i j) (parabolaNorm m j k) (parabolaNorm m i k) ∧
    parabolaNorm m i j ≠ parabolaNorm m j k ∧
    parabolaNorm m i j < parabolaNorm m i k ∧
    parabolaNorm m j k < parabolaNorm m i k := by
  let a : ℤ := j - (i:ℤ)
  let b : ℤ := k - (j:ℤ)
  let u := parabolaRise m i j
  let v := parabolaRise m j k
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hu : 0 < u := by dsimp [u,parabolaRise]; positivity
  have hv : 0 < v := by dsimp [v,parabolaRise]; positivity
  have add : parabolaNorm m i k = sq (a+b) (u+v) := by
    have p : a + b = (k:ℤ) - i := by dsimp [a,b]; ring
    have q : u + v = parabolaRise m i k := by dsimp [u,v,parabolaRise]; ring
    rw [p,q]; rfl
  rw [add]
  change triangle (sq a u) (sq b v) _ ∧ sq a u ≠ sq b v ∧ sq a u < _ ∧ sq b v < _
  refine ⟨?_,?_,sq_strict ha.le hu.le (by omega) (by omega),
    sq_strict hb.le hv.le (by omega) (by omega)⟩
  · have det : a*v-u*b = a*b*((k:ℤ)-i) := by dsimp [a,b,u,v,parabolaRise]; ring
    have hki : (0:ℤ) < k - (i:ℤ) := by omega
    have pos : 0 < a*v-u*b := det.symm ▸ mul_pos (mul_pos ha hb) hki
    have t := tri_sq (x:=a) (y:=u) (u:= -b) (v:= -v)
      (by rw [mul_neg,mul_neg]; omega)
    simpa [sq,sub_neg_eq_add] using t
  · by_cases h : a ≤ b
    · have uv : u < v := by
        change a * ((m:ℤ)^2+1+i+j) < b * ((m:ℤ)^2+1+j+k)
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h (by omega) (by positivity) hb
      exact (sq_strict ha.le hu.le h uv).ne
    · have vu : v < u := by
        have step : b + 1 ≤ a := by omega
        have cap : b*((k:ℤ)-i) ≤ (m:ℤ)^2 := by
          rw [pow_two]
          exact mul_le_mul (by dsimp [b]; omega) (by omega) (by omega) (by omega)
        have bound := mul_le_mul_of_nonneg_right step (show 0 ≤ (m:ℤ)^2+1+i+j by positivity)
        change b * ((m:ℤ)^2+1+j+k) < a * ((m:ℤ)^2+1+i+j)
        linarith
      exact (sq_strict hb.le hv.le (by omega) vu).ne'


private lemma lattice_mul {s a : ℕ} (hs : latticeLength s) (ha : latticeLength a) :
    latticeLength (s*a) := by
  obtain ⟨u,v,rfl⟩ := hs
  obtain ⟨x,y,rfl⟩ := ha
  have h : sq ((u:ℤ)*x-v*y) ((u:ℤ)*y+v*x) = (u^2+v^2)*(x^2+y^2) := by
    apply Nat.cast_injective (R:=ℤ)
    rw [sq_cast]
    push_cast
    ring
  rw [← h]
  apply lattice_sq

private lemma triangle_mul {s a b c : ℕ} (hs : latticeLength s) (ps : 0 < s)
    (t : triangle a b c) : triangle (s*a) (s*b) (s*c) := by
  obtain ⟨u,v,hs⟩ := hs
  obtain ⟨x,y,z,w,det,qa,qb,qc⟩ := t
  have eq : (s:ℤ) = (u:ℤ)^2 + v^2 := by exact_mod_cast hs.symm
  refine ⟨u*x-v*y,u*y+v*x,u*z-v*w,u*w+v*z,?_,?_,?_,?_⟩
  · apply sub_ne_zero.mp
    have h : (s:ℤ) * (x*w-y*z) ≠ 0 := mul_ne_zero (by omega) (sub_ne_zero.mpr det)
    rw [eq] at h
    convert h using 1
    ring
  · rw [Nat.cast_mul,eq,← qa]; ring
  · rw [Nat.cast_mul,eq,← qb]; ring
  · rw [Nat.cast_mul,eq,← qc]; ring

/-- Dilation by any lattice norm forces an edge beyond the first k bins. -/
theorem large_bin_multiple {f : ℕ → ℕ} (hf : greedy f) (k : ℕ) {s : ℕ}
    (ps : 0 < s) (hs : latticeLength s) :
    ∃ d, 0 < d ∧ d ≤ diameterBound (triangleBudget k) ∧ latticeLength d ∧
      k < f (s*d) := by
  let m := triangleBudget k
  let c := fun i j => f (s * parabolaNorm m i j)
  have localEdge {i j : ℕ} (ij : i < j) (jm : j ≤ m) :
      0 < c i j ∧ parabolaNorm m i j ≤ diameterBound m := by
    obtain ⟨pos,bound⟩ := parabola_bounds ij jm
    exact ⟨((hf _ (Nat.mul_pos ps pos)).1 (lattice_mul hs (lattice_sq _ _))).1.1,bound⟩
  by_contra! bad
  have color : ∀ i ∈ range (m+1), ∀ j ∈ range (m+1), i < j → c i j ∈ Icc 1 k := by
    intro i _ j hj ij
    have jm := Nat.le_of_lt_succ (mem_range.mp hj)
    obtain ⟨pos,bound⟩ := localEdge ij jm
    exact mem_Icc.mpr ⟨pos,bad _ (parabola_bounds ij jm).1 bound (lattice_sq _ _)⟩
  have lim := palette_bound c _ _ color (by
    intro i _ j _ l hl ij jl eq1 eq2
    have lm := Nat.le_of_lt_succ (mem_range.mp hl)
    have jm := jl.le.trans lm
    obtain ⟨t,ab,ac,bc⟩ := parabola_triangle ij jl lm
    exact no_monochrome hf (Nat.mul_pos ps (parabola_bounds ij jm).1)
      (Nat.mul_pos ps (parabola_bounds jl lm).1)
      (Nat.mul_pos ps (parabola_bounds (ij.trans jl) lm).1)
      (fun h => ab (Nat.eq_of_mul_eq_mul_left ps h))
      (Nat.mul_lt_mul_of_pos_left ac ps).ne (Nat.mul_lt_mul_of_pos_left bc ps).ne
      (localEdge ij jm).1 (triangle_mul hs ps t) rfl eq2.symm eq1.symm)
  rw [card_range,Nat.card_Icc] at lim
  simp only [Nat.add_sub_cancel] at lim
  exact (Nat.not_succ_le_self m) lim

/-- An obstruction at c contains a strictly shorter side at least c/4. -/
theorem blocker {f : ℕ → ℕ} (hf : greedy f) {k c : ℕ} (pk : 0 < k) (pc : 0 < c)
    (big : k < f c) :
    ∃ a b, 0 < a ∧ a < b ∧ b < c ∧ f a = k ∧ f b = k ∧ triangle a b c ∧ c < 4*b := by
  have hc : latticeLength c := by
    by_contra no
    have := (hf c pc).2 no
    omega
  have blocked : ¬ admissible f c k := fun ha => big.not_ge (((hf c pc).1 hc).2 ha)
  unfold admissible at blocked
  push Not at blocked
  obtain ⟨a,b,pa,ab,bc,fa,fb,t⟩ := blocked pk
  refine ⟨a,b,pa,ab,bc,fa,fb,t,?_⟩
  obtain ⟨x,y,u,v,_,qa,qb,qc⟩ := t
  have cap : (c:ℤ) ≤ 2 * (a+b : ℤ) := by
    nlinarith [sq_nonneg (x+u),sq_nonneg (y+v)]
  omega

/-- For every positive threshold, the indicated bin recurs in an explicit
multiplicative interval. There is no lower bound on the bin number besides 1. -/
theorem bin_in_interval {f : ℕ → ℕ} (hf : greedy f) {k : ℕ} (pk : 0 < k)
    (X : ℕ) (pX : 0 < X) :
    ∃ b, X < b ∧ b ≤ 16 * diameterBound (triangleBudget k) * X ∧ f b = k := by
  let r := X.sqrt
  let s := (2*(r+1))^2
  have h0 : r^2 ≤ X := by simpa only [r,pow_two] using Nat.sqrt_le X
  have h1 : X < (r+1)^2 := by simpa only [r,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
  have hr : 1 ≤ r := by
    by_contra! bad
    have : r = 0 := by omega
    simp [this] at h1
    omega
  have lo : 4*X < s := by dsimp [s]; nlinarith
  have hi : s ≤ 16*X := by dsimp [s]; nlinarith [Nat.mul_le_mul_left r hr]
  have lat : latticeLength s := ⟨2*(r+1),0,by simp [s]⟩
  obtain ⟨d,pd,bd,_,hd⟩ := large_bin_multiple hf k (by omega) lat
  have l : s ≤ s*d := Nat.le_mul_of_pos_right s pd
  have u : s*d ≤ 16 * diameterBound (triangleBudget k) * X := by
    exact (Nat.mul_le_mul hi bd).trans_eq (by ring)
  obtain ⟨_,b,_,_,bc,_,fb,_,cb⟩ := blocker hf pk (by omega) hd
  exact ⟨b,by omega,by omega,fb⟩

theorem every_bin_infinite {f : ℕ → ℕ} (hf : greedy f) {k : ℕ} (pk : 0 < k) :
    Set.Infinite {n | f n = k} := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨n,hn,_,eq⟩ := bin_in_interval hf pk (x+1) (by omega)
  exact ⟨n,eq,by omega⟩

end HamiltonBins

#print axioms HamiltonBins.large_bin_multiple
#print axioms HamiltonBins.bin_in_interval
#print axioms HamiltonBins.every_bin_infinite
