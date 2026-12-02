import LatticeColoring.BinGeometry

namespace HamiltonBins
open OMA.S_oeis_a382518

structure Seeds (f : ℕ → ℕ) : Prop where
  one : ∀ n ∈ ([2,4,8,16,18,36] : List ℕ), f n = 1
  two : ∀ n ∈ ([10,20,40] : List ℕ), f n = 2
  three : ∀ n ∈ ([13,17,25,29] : List ℕ), f n = 3

structure Frame (f : ℕ → ℕ) (x y : ℤ) : Prop where
  greedy' : greedy f
  lo : 11 ≤ x
  ypos : 0 ≤ y
  slope : y ≤ x
  parity : (x+y)%2 = 0
  color : f (sq x y) = 3
  earlier : ∀ k, 0<k → k<sq x y → f k=3 → Odd k

private theorem radial_parity {x y a b : ℤ} (v : (x+y)%2=0) (p : (a+b)%2=1) :
    sq (x-a) (y-b)%2=1 := by
  have h := sq_mod (x-a) (y-b)
  omega

theorem radial_label {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y)
    (a b : ℤ) (seed : f (sq a b)=3) (par : (a+b)%2=1)
    (short : a^2+b^2 ≤ 29) (pos : 0<a^2+b^2)
    (dot : a^2+b^2 < 2*(x*a+y*b)) (cross : x*b ≠ y*a) :
    f (sq (x-a) (y-b)) = 1 ∨ f (sq (x-a) (y-b)) = 2 := by
  have hx := H.lo
  have bound : 4*(a^2+b^2) < x^2+y^2 := by
    nlinarith [sq_nonneg y,mul_nonneg (show 0≤x-11 by omega) (show 0≤x+11 by omega)]
  have separation : a^2+b^2 < (x-a)^2+(y-b)^2 := by
    nlinarith [sq_nonneg (x-2*a),sq_nonneg (y-2*b)]
  have d1 := sq_cast x y
  have d2 := sq_cast a b
  have d3 := sq_cast (x-a) (y-b)
  have hp : 0<sq a b := by omega
  have pR : sq a b < sq (x-a) (y-b) := by omega
  have Rn : sq (x-a) (y-b) < sq x y := by
    have z : (x-a)^2+(y-b)^2<x^2+y^2 := by nlinarith
    omega
  have odd : Odd (sq (x-a) (y-b)) := Nat.odd_iff.mpr (radial_parity H.parity par)
  have label := odd_allowed H.greedy' H.earlier Rn odd (lattice_sq _ _)
  have bad : f (sq (x-a) (y-b)) ≠ 3 := by
    intro hr
    exact no_monochrome H.greedy' (by omega) hp (by omega) (by omega) (by omega)
      (by omega) (by decide) (tri_sq cross) H.color seed hr
  omega

theorem radial_conflict {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y)
    (a b c d : ℤ) (k : ℕ) (hk : 0<k) (seed : f (sq (c-a) (d-b))=k)
    (p : (a+b)%2=1) (q : (c+d)%2=1)
    (even : (sq (c-a) (d-b))%2=0) (pd : 0<sq (c-a) (d-b))
    (ne : (x-a)^2+(y-b)^2 ≠ (x-c)^2+(y-d)^2)
    (cross : (x-a)*(y-d) ≠ (y-b)*(x-c)) :
    ¬(f (sq (x-a) (y-b))=k ∧ f (sq (x-c) (y-d))=k) := by
  rintro ⟨ha,hb⟩
  have oa := radial_parity H.parity p
  have ob := radial_parity H.parity q
  have H₁ := sq_cast (x-a) (y-b)
  have H₂ := sq_cast (x-c) (y-d)
  have tri := tri_sq cross
  rw [show (x-a)-(x-c)=c-a by ring,show (y-b)-(y-d)=d-b by ring] at tri
  exact no_monochrome H.greedy' (by omega) (by omega) pd (by omega) (by omega)
    (by omega) hk tri ha hb seed

end HamiltonBins
