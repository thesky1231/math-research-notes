import LatticeColoring.Definitions

namespace HamiltonBins
open OMA.S_oeis_a382518

def sq (x y : ℤ) : ℕ := x.natAbs ^ 2 + y.natAbs ^ 2

theorem sq_cast (x y : ℤ) : ((sq x y : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
  simp [sq,sq_abs]

theorem lattice_sq (x y : ℤ) : latticeLength (sq x y) :=
  ⟨x.natAbs, y.natAbs, rfl⟩

theorem tri_sq {x y u v : ℤ} (h : x*v ≠ y*u) :
    triangle (sq x y) (sq u v) (sq (x-u) (y-v)) :=
  ⟨x,y,u,v,h,(sq_cast _ _).symm,(sq_cast _ _).symm,(sq_cast _ _).symm⟩

private theorem swapAB {a b c : ℕ} (h : triangle a b c) : triangle b a c := by
  obtain ⟨x,y,u,v,hn,ha,hb,hc⟩ := h
  exact ⟨u,v,x,y,by intro eq; apply hn; linarith, hb,ha,by linarith⟩

private theorem swapBC {a b c : ℕ} (h : triangle a b c) : triangle a c b := by
  obtain ⟨x,y,u,v,hn,ha,hb,hc⟩ := h
  exact ⟨x,y,x-u,y-v,by intro eq; apply hn; nlinarith,ha,hc,by simpa using hb⟩

private theorem ordered {f : ℕ → ℕ} (hf : greedy f) {a b c k : ℕ}
    (p : 0<a) (ab : a<b) (bc : b<c) (hk : 0<k) (t : triangle a b c)
    (fa : f a=k) (fb : f b=k) (fc : f c=k) : False := by
  have hc := hf c (by omega)
  have lc : latticeLength c := by by_contra h; have := hc.2 h; omega
  exact (hc.1 lc).1.2 ⟨a,b,p,ab,bc,fa.trans fc.symm,fb.trans fc.symm,t⟩

theorem no_monochrome {f : ℕ → ℕ} (hf : greedy f) {a b c k : ℕ}
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (hk : 0<k) (t : triangle a b c) (fa : f a=k) (fb : f b=k) (fc : f c=k) : False := by
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne ac with j|j <;>
    rcases lt_or_gt_of_ne bc with l|l <;> first
    | omega
    | exact ordered hf pa (by omega) (by omega) hk t fa fb fc
    | exact ordered hf pa (by omega) (by omega) hk (swapBC t) fa fc fb
    | exact ordered hf pb (by omega) (by omega) hk (swapAB t) fb fa fc
    | exact ordered hf pb (by omega) (by omega) hk (swapBC (swapAB t)) fb fc fa
    | exact ordered hf pc (by omega) (by omega) hk (swapAB (swapBC t)) fc fa fb
    | exact ordered hf pc (by omega) (by omega) hk (swapBC (swapAB (swapBC t))) fc fb fa

theorem tri_even {a b c : ℕ} (t : triangle a b c) : Even (a+b+c) := by
  obtain ⟨x,y,u,v,_,h1,h2,h3⟩ := t
  have e : Even ((a:ℤ)+b+c) :=
    ⟨x^2+y^2+u^2+v^2-x*u-y*v,by nlinarith⟩
  exact_mod_cast e

theorem odd_allowed {f : ℕ → ℕ} (hf : greedy f) {n d : ℕ}
    (earlier : ∀ k, 0<k → k<n → f k=3 → Odd k)
    (hd : d<n) (od : Odd d) (ld : latticeLength d) :
    0<f d ∧ f d≤3 := by
  obtain ⟨z,hz⟩ := od
  have low := (hf d (by omega)).1 ld
  refine ⟨low.1.1,low.2 ?_⟩
  refine ⟨by decide,?_⟩
  rintro ⟨a,b,p,ab,bc,fa,fb,t⟩
  obtain ⟨x,hx⟩ := earlier a p (by omega) fa
  obtain ⟨y,hy⟩ := earlier b (by omega) (by omega) fb
  obtain ⟨w,hw⟩ := tri_even t
  omega

theorem sq_mod (x y : ℤ) : (sq x y : ℤ)%2 = (x+y)%2 := by
  rw [sq_cast]
  have h (a : ℤ) : a^2%2=a%2 := by
    rw [pow_two,Int.mul_emod]
    rcases (show a%2=0 ∨ a%2=1 by omega) with z|z <;> simp [z]
  rw [Int.add_emod (x^2) (y^2),h,h,←Int.add_emod]

end HamiltonBins
