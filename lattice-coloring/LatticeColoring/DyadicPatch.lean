import LatticeColoring.DyadicSeeds

/-! A fixed five-point test. The test uses two triangles sharing a vertex.
Their edge colors are (1,2,1) and (2,1,2), respectively. The test forces
a hit near any even vector with sufficiently large coordinates. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518

abbrev Point := ℤ × ℤ
abbrev norm (p : Point) := sq p.1 p.2
abbrev ray (x y : ℤ) (p : Point) := sq (x-p.1) (y-p.2)
abbrev gap (p q : Point) := sq (q.1-p.1) (q.2-p.2)

abbrev Anchor (p : Point) :=
  norm p ∈ starters ∧ norm p ≤ 29 ∧ (p.1+p.2)%2 = 1

/-- The five lengths from the origin, followed by both colored triangles. -/
abbrev Patch (p a b c d : Point) :=
  Anchor p ∧ Anchor a ∧ Anchor b ∧ Anchor c ∧ Anchor d ∧
  gap p a ∈ connectors ∧ gap a b = 10 ∧ gap b p ∈ connectors ∧
  gap p c = 10 ∧ gap c d ∈ connectors ∧ gap d p = 10

abbrev Forward (x y : ℤ) (p : Point) :=
  p.1^2+p.2^2 < 2*(x*p.1+y*p.2) ∧ x*p.2 ≠ y*p.1

/-- Linear tests for distinct radial lengths and noncollinearity at a connector. -/
abbrev Apart (x y : ℤ) (p q : Point) :=
  2*(x*(q.1-p.1)+y*(q.2-p.2)) ≠ q.1^2+q.2^2-p.1^2-p.2^2 ∧
  x*(p.2-q.2)+y*(q.1-p.1) ≠ p.2*q.1-p.1*q.2

structure Fits (x y : ℤ) (p a b c d : Point) : Prop where
  fp : Forward x y p
  fa : Forward x y a
  fb : Forward x y b
  fc : Forward x y c
  fd : Forward x y d
  pa : Apart x y p a
  ab : Apart x y a b
  bp : Apart x y b p
  pc : Apart x y p c
  cd : Apart x y c d
  dp : Apart x y d p

variable {f : ℕ → ℕ} {s k : ℕ} {x y : ℤ}

theorem Forward.shorter {p : Point} (h : Forward x y p) : ray x y p < sq x y := by
  have a := sq_cast (x-p.1) (y-p.2)
  have b := sq_cast x y
  have lt : ((ray x y p : ℕ) : ℤ) < (sq x y : ℤ) := by
    unfold ray
    linarith [h.1]
  exact_mod_cast lt

theorem odd_ray {p : Point} (par : (x+y)%2=0) (op : (p.1+p.2)%2=1) :
    Odd (ray x y p) := by
  have h := sq_mod (x-p.1) (y-p.2)
  unfold ray
  rw [Nat.odd_iff]
  omega

theorem no_pair (H : Layer f s k) {p q : Point} {j : ℕ}
    (par : (x+y)%2=0) (op : (p.1+p.2)%2=1) (oq : (q.1+q.2)%2=1)
    (sep : Apart x y p q) (valid : 0 < gap p q) (positive : 0<j)
    (conn : f (s * gap p q) = j) :
    ¬(f (s * ray x y p) = j ∧ f (s * ray x y q) = j) := by
  rintro ⟨lp,lq⟩
  have oddP := Nat.odd_iff.mp (odd_ray par op)
  have oddQ := Nat.odd_iff.mp (odd_ray par oq)
  have evenG : (gap p q)%2=0 := by
    have := sq_mod (q.1-p.1) (q.2-p.2)
    unfold gap
    omega
  have ne : ray x y p ≠ ray x y q := by
    intro eq
    apply sep.1
    have cast := congrArg (fun t : ℕ => (t:ℤ)) eq
    unfold ray at cast
    simp only [sq_cast] at cast
    linarith
  have det : (x-p.1)*(y-q.2) ≠ (y-p.2)*(x-q.1) := by
    intro eq
    apply sep.2
    linarith
  have t := tri_sq det
  rw [show (x-p.1)-(x-q.1)=q.1-p.1 by ring,
    show (y-p.2)-(y-q.2)=q.2-p.2 by ring] at t
  exact H.forbid (a:=ray x y p) (b:=ray x y q) (c:=gap p q)
    (by omega) (by omega) valid ne (by omega) (by omega) positive t lp lq conn

/-- A layer hit in the lens formed by the circles about 0 and (x,y). -/
def Hit (f : ℕ → ℕ) (s k : ℕ) (x y : ℤ) : Prop :=
  ∃ p : Point, Anchor p ∧ Forward x y p ∧ f (s * ray x y p)=k

private theorem hit_of_patch (H : Layer f s k) (D : Seeds f s)
    (par : (x+y)%2=0)
    (earlier : ∀ m, 0 < m → m < sq x y → f (s*m)=k → Odd m)
    {p a b c d : Point} (test : Patch p a b c d) (fit : Fits x y p a b c d) :
    Hit f s k x y := by
  by_contra miss
  let L := fun r : Point => f (s * ray x y r)
  have label {r : Point} (hr : Anchor r) (fr : Forward x y r) :
      L r = 1 ∨ L r = 2 := by
    have options := H.choice (odd_ray par hr.2.2) (lattice_sq _ _)
      (fun u pu lt => earlier u pu (lt_trans lt fr.shorter))
    rcases options with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (miss ⟨r,hr,fr,h⟩)
  have one {r t : Point} (hr : Anchor r) (ht : Anchor t)
      (sep : Apart x y r t) (g : gap r t ∈ connectors) :
      ¬ (L r=1 ∧ L t=1) :=
    no_pair H par hr.2.2 ht.2.2 sep
      (by simp [connectors] at g; omega) (by decide) (D.one _ g)
  have two {r t : Point} (hr : Anchor r) (ht : Anchor t)
      (sep : Apart x y r t) (g : gap r t = 10) :
      ¬ (L r=2 ∧ L t=2) :=
    no_pair H par hr.2.2 ht.2.2 sep (by omega) (by decide) (by rw [g,D.two])
  obtain ⟨hp,ha,hb,hc,hd,pa,ab,bp,pc,cd,dp⟩ := test
  rcases label hp fit.fp with u|u
  · have v := (label ha fit.fa).resolve_left (fun e => one hp ha fit.pa pa ⟨u,e⟩)
    have w := (label hb fit.fb).resolve_right (fun e => two ha hb fit.ab ab ⟨v,e⟩)
    exact one hb hp fit.bp bp ⟨w,u⟩
  · have v := (label hc fit.fc).resolve_right (fun e => two hp hc fit.pc pc ⟨u,e⟩)
    have w := (label hd fit.fd).resolve_left (fun e => one hc hd fit.cd cd ⟨v,e⟩)
    exact two hd hp fit.dp dp ⟨w,u⟩

private theorem fits_A (hx : 8 ≤ x) (hy : 0 ≤ y) (hs : y ≤ x) (par : (x+y)%2=0)
    (useA : x ≠ 4*y ∧ 2*x ≠ 5*y ∧ x ≠ 3*y+6) :
    Fits x y (4,1) (2,3) (5,2) (3,-2) (5,-2) := by
  constructor <;> norm_num [Forward,Apart] <;> omega

private theorem fits_B (hx : 8 ≤ x) (hy : 0 ≤ y) (hs : y ≤ x) (par : (x+y)%2=0)
    (sum : 10 < x+y) (useB : ¬(x ≠ 4*y ∧ 2*x ≠ 5*y ∧ x ≠ 3*y+6)) :
    Fits x y (4,3) (3,2) (4,-1) (1,4) (5,0) := by
  constructor <;> norm_num [Forward,Apart] <;> omega

/-- Both patterns only use the common connectors 2,4,8,10,16,32. -/
theorem Layer.hit (H : Layer f s k) (D : Seeds f s)
    (hx : 8 ≤ x) (hy : 0 ≤ y) (hs : y ≤ x) (sum : 10 < x+y)
    (par : (x+y)%2=0)
    (earlier : ∀ m, 0 < m → m < sq x y → f (s*m)=k → Odd m) :
    Hit f s k x y := by
  by_cases h : x ≠ 4*y ∧ 2*x ≠ 5*y ∧ x ≠ 3*y+6
  · exact hit_of_patch H D par earlier (by decide) (fits_A hx hy hs par h)
  · exact hit_of_patch H D par earlier (by decide) (fits_B hx hy hs par sum h)

end HamiltonBins.Dyadic
