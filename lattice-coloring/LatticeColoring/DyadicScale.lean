import LatticeColoring.BinGeometry

/-! Inverting the similarity (x,y) ↦ (x+y,x−y) on the even sublattice.
After removing the first two bins, a new layer starts once the surviving
indices are all multiples of the same scale. -/

namespace HamiltonBins.Dyadic
open OMA.S_oeis_a382518

/-- Squared lengths and nondegenerate triangles descend and lift at this scale. -/
structure Scale (s : ℕ) : Prop where
  pos : 0 < s
  length : ∀ n, latticeLength (s*n) ↔ latticeLength n
  tri : ∀ a b c, triangle (s*a) (s*b) (s*c) ↔ triangle a b c

private theorem split_even {x y : ℤ} {n : ℕ} (h : x^2+y^2 = ↑(2*n : ℕ)) :
    ∃ u v : ℤ, x = u+v ∧ y = u-v ∧ u^2+v^2 = n := by
  have parity := sq_mod x y
  rw [sq_cast, h] at parity
  norm_num at h parity
  obtain ⟨u,v,hx,hy⟩ : ∃ u v : ℤ, x = u+v ∧ y = u-v :=
    ⟨(x+y)/2, (x-y)/2, by omega, by omega⟩
  refine ⟨u,v,hx,hy,?_⟩
  rw [hx,hy] at h
  linarith

theorem scale_one : Scale 1 := by
  constructor <;> simp

theorem scale_two : Scale 2 := by
  constructor
  · decide
  · intro n
    constructor
    · rintro ⟨x,y,h⟩
      obtain ⟨u,v,_,_,hu⟩ := split_even (x:=x) (y:=y) (n:=n) (by exact_mod_cast h)
      have eq : sq u v = n := by exact_mod_cast (sq_cast u v).trans hu
      exact eq ▸ lattice_sq u v
    · rintro ⟨x,y,h⟩
      have h' : (x : ℤ)^2 + (y : ℤ)^2 = n := by exact_mod_cast h
      have eq : sq ((x:ℤ)+y) ((x:ℤ)-y) = 2*n := by
        apply Nat.cast_injective (R:=ℤ)
        rw [sq_cast]
        push_cast
        linarith
      exact eq ▸ lattice_sq _ _
  · intro a b c
    constructor
    · rintro ⟨x,y,u,v,ne,ha,hb,hc⟩
      obtain ⟨i,j,hx,hy,ia⟩ := split_even ha
      obtain ⟨p,q,hu,hv,pb⟩ := split_even hb
      rw [hx,hy,hu,hv] at ne hc
      refine ⟨i,j,p,q,?_,ia,pb,?_⟩
      · intro h
        apply ne
        linarith
      · push_cast at hc
        linarith
    · rintro ⟨x,y,u,v,ne,ha,hb,hc⟩
      refine ⟨x+y,x-y,u+v,u-v,?_,?_,?_,?_⟩
      · intro h
        apply ne
        linarith
      all_goals push_cast; linarith

theorem Scale.double {s : ℕ} (S : Scale s) : Scale (s*2) := by
  refine ⟨by have := S.pos; omega, ?_, ?_⟩
  · intro n
    rw [mul_assoc, S.length, scale_two.length]
  · intro a b c
    rw [mul_assoc, mul_assoc, mul_assoc, S.tri, scale_two.tri]

/-- The portion of a greedy coloring after ignoring bins 1 and 2.

Every length that reaches bin k must be a multiple of s. Conversely, among
multiples of s none of bins 3 through k−1 can still occur. -/
structure Layer (f : ℕ → ℕ) (s k : ℕ) : Prop where
  greedy' : greedy f
  scale : Scale s
  first : 3 ≤ k
  divides : ∀ n, 0 < n → k ≤ f n → s ∣ n
  skips : ∀ d, 0 < d → 3 ≤ f (s*d) → k ≤ f (s*d)

variable {f : ℕ → ℕ} {s k : ℕ}

theorem firstLayer (g : greedy f) : Layer f 1 3 :=
  ⟨g,scale_one,le_rfl,fun n _ _ => one_dvd n,fun _ _ h => h⟩

theorem Layer.forbid (H : Layer f s k) {a b c j : ℕ}
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (hj : 0<j) (t : triangle a b c)
    (fa : f (s*a)=j) (fb : f (s*b)=j) (fc : f (s*c)=j) : False := by
  have hs := H.scale.pos
  exact no_monochrome H.greedy' (by positivity) (by positivity) (by positivity)
    (fun h => ab (Nat.eq_of_mul_eq_mul_left hs h))
    (fun h => ac (Nat.eq_of_mul_eq_mul_left hs h))
    (fun h => bc (Nat.eq_of_mul_eq_mul_left hs h))
    hj ((H.scale.tri a b c).mpr t) fa fb fc

/-- If the preceding members of the layer all have odd reduced length,
every odd reduced length can enter this layer or an earlier bin. -/
theorem Layer.choice (H : Layer f s k) {d : ℕ}
    (od : Odd d) (ld : latticeLength d)
    (earlier : ∀ a, 0<a → a<d → f (s*a)=k → Odd a) :
    f (s*d)=1 ∨ f (s*d)=2 ∨ f (s*d)=k := by
  have hs := H.scale.pos
  have hk := H.first
  have hd : 0<d := by obtain ⟨i,hi⟩ := od; omega
  have policy := (H.greedy' (s*d) (by positivity)).1 ((H.scale.length d).mpr ld)
  have adm : admissible f (s*d) k := by
    refine ⟨by omega, ?_⟩
    rintro ⟨a,b,pa,lt,bd,fa,fb,t⟩
    obtain ⟨u,rfl⟩ := H.divides a pa (le_of_eq fa.symm)
    obtain ⟨v,rfl⟩ := H.divides b (by omega) (le_of_eq fb.symm)
    have uv := (Nat.mul_lt_mul_left hs).mp lt
    have vd := (Nat.mul_lt_mul_left hs).mp bd
    have pu : 0<u := Nat.pos_of_mul_pos_left pa
    obtain ⟨i,hi⟩ := earlier u pu (by omega) fa
    obtain ⟨j,hj⟩ := earlier v (by omega) vd fb
    obtain ⟨m,hm⟩ := od
    obtain ⟨r,hr⟩ := tri_even ((H.scale.tri u v d).mp t)
    omega
  have lb := policy.1.1
  have ub := policy.2 adm
  have gap := H.skips d hd
  omega

/-- The exact transition from an odd layer to the next even sublattice. -/
theorem Layer.next (H : Layer f s k)
    (pure : ∀ d, 0<d → f (s*d)=k → Odd d) :
    Layer f (s*2) (k+1) := by
  have hs := H.scale.pos
  refine ⟨H.greedy',H.scale.double,by have := H.first; omega,?_,?_⟩
  · intro n hn high
    obtain ⟨d,rfl⟩ := H.divides n hn (by omega)
    have hd : 0<d := Nat.pos_of_mul_pos_left hn
    rcases Nat.even_or_odd d with e|o
    · obtain ⟨a,ha⟩ := e
      exact ⟨a,by rw [ha]; ring⟩
    · have lat : latticeLength (s*d) := by
        by_contra notLat
        have := (H.greedy' (s*d) hn).2 notLat
        omega
      have options := H.choice o ((H.scale.length d).mp lat) (fun a ha _ => pure a ha)
      have hk := H.first
      omega
  · intro d hd hf
    rw [mul_assoc] at hf ⊢
    have bound := H.skips (2*d) (by omega) hf
    by_contra! h
    obtain ⟨a,ha⟩ := pure (2*d) (by omega) (by omega)
    omega

end HamiltonBins.Dyadic
