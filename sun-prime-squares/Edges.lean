import A232898

/-!
# Two entire boundary rows

The upper digit is 0 or (p−1)/2. These cases admit unconditional
witnesses through the adjacent quotient and the signs of U.
-/
open Nat ZMod
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

lemma W_unit {i : ℕ} (hi : 2*i+1<p) : W p i ≠ 0 := by
  unfold W
  rw [Nat.cast_mul]
  exact mul_ne_zero (nz_cast (by omega) hi) (central_unit (by omega))

lemma W_negative (hp : 43≤p) :
    ∃ b : ℕ, 2*b+1<p ∧ quadraticChar (ZMod p) (W p b) = -1 := by
  by_contra! bad
  have good (i : ℕ) (hi : 2*i+1<p) : quadraticChar (ZMod p) (W p i) = 1 :=
    (quadraticChar_dichotomy (W_unit hi)).resolve_right (bad i hi)
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨h,hh⟩ := odd
  apply quad_parity_contradiction hp (by omega : 0+(p-1)+1=p) (by omega) (by omega) (by omega)
  intro v ve ne nv
  let t := v.val/2
  have vt : 2*t=v.val := by dsimp [t]; omega
  have tv : (↑(2*t : ℕ):ZMod p)=v := by rw [vt,natCast_zmod_val]
  have tn : 0<t := by
    by_contra! fail
    exact ne (by rw [← tv,show 2*t=0 by omega])
  have lt : 2*t+1 < p := by
    have hv := v.val_lt
    by_contra! fail
    exact nv (by rw [←tv,show 2*t=p-1 by omega])
  let a := t-1
  have at' : a+1=t := by dsimp [a];omega
  have g := W_rec (p:=p) a
  have ca : (↑a:ZMod p)+1=t := by rw [←Nat.cast_add_one,at']
  rw [at',ca] at g
  have gv := congrArg (quadraticChar (ZMod p)) g
  simp only [map_mul,good t lt,good a (by omega),mul_one] at gv
  have nt := nz_cast tn (by omega : t<p)
  have ns : quadraticChar (ZMod p) ((t:ZMod p)*(4*(t:ZMod p)+2)) = 1 := by
    rw [map_mul,←gv,←sq,quadraticChar_sq_one nt]
  have e : (↑(p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
  rw [e,← tv,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  convert ns using 2
  ring

lemma square_target (hp : 43≤p) {x : ℕ} (hx : 2*x<p) :
    ∃ b : ℕ, 2*b+1<p ∧ ∃ r : ZMod p, r≠0 ∧
      r^2 = 2*(x.centralBinom:ZMod p)*W p b := by
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  have hz := mul_ne_zero h2 (central_unit hx)
  have sign : ∃ b : ℕ, 2*b+1<p ∧
      quadraticChar (ZMod p) (2*(x.centralBinom:ZMod p)*W p b) = 1 := by
    rcases quadraticChar_dichotomy hz with h|h
    · refine ⟨0,by omega,?_⟩
      rw [show W p 0=1 by simp [W],mul_one,h]
    · obtain ⟨b,hb,g⟩ := W_negative hp
      exact ⟨b,hb,by rw [map_mul,h,g];norm_num⟩
  obtain ⟨b,hb,eq⟩ := sign
  have ne := mul_ne_zero hz (W_unit hb)
  obtain ⟨r,hr⟩ := (quadraticChar_one_iff_isSquare ne).mp eq
  exact ⟨b,hb,r,by intro h;apply ne;rw [hr,h,zero_mul],by rw [hr,sq]⟩

lemma half_root (hp : 43≤p) {r : ZMod p} (ne : r≠0) :
    ∃ d : ℕ, 0<d ∧ 2*d<p ∧ (d:ZMod p)^2=r^2 := by
  have pos : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr ne)
  have lt := r.val_lt
  obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases small : 2*r.val<p
  · exact ⟨r.val,pos,small,by rw [natCast_zmod_val]⟩
  · have hv := ZMod.neg_val r
    rw [if_neg ne] at hv
    exact ⟨(-r).val,by omega,by omega,by rw [natCast_zmod_val,neg_sq]⟩

lemma odd_root (hp : 43≤p) {r : ZMod p} (ne : r≠0) :
    ∃ d : ℕ, 2*d+1<p ∧ (2*(d:ZMod p)+1)^2=r^2 := by
  have pos : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr ne)
  have lt := r.val_lt
  obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hv := ZMod.neg_val r
  rw [if_neg ne] at hv
  obtain ⟨z,odd,sq'⟩ : ∃ z : ZMod p, z.val%2=1 ∧ z^2=r^2 := by
    by_cases o : r.val%2=1
    · exact ⟨r,o,rfl⟩
    · exact ⟨-r,by omega,neg_sq _⟩
  have ez : 2*(z.val/2)+1=z.val := by omega
  have ec : 2*(↑(z.val/2:ℕ):ZMod p)+1=z := by
    have f := congrArg (fun n : ℕ => (n:ZMod p)) ez
    push_cast at f
    simpa using f
  exact ⟨z.val/2,by have := z.val_lt;omega,by rw [ec,sq']⟩

lemma boundary_low (hp : 43≤p) {x : ℕ} (hx : 2*x<p) :
    SquareResidues.Hit p x 0 := by
  obtain ⟨b,hb,r,ne,eq⟩ := square_target hp hx
  obtain ⟨d,hd,ds,e⟩ := half_root hp ne
  let j := d-1
  have hj : j+1=d := by dsimp [j];omega
  have hstep : d*centralBinom d=2*SquareResidues.U j := by
    have h := succ_mul_centralBinom_succ j
    rw [hj,mul_assoc] at h
    exact h
  have g := congrArg (fun n : ℕ => (n:ZMod p)) hstep
  push_cast at g
  apply SquareResidues.ratio_hit (b:=b) (d:=d) (j:=j) Fact.out hx (by omega) ds hb (by omega)
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [mul_zero,zero_add,Nat.cast_mul]
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  apply mul_left_cancel₀ h2
  change (r:ZMod p)^2 = 2*(x.centralBinom:ZMod p)*↑(SquareResidues.U b) at eq
  linear_combination -(d:ZMod p)*g + (d.centralBinom:ZMod p)*e + (d.centralBinom:ZMod p)*eq

lemma boundary_high (hp : 43≤p) {x : ℕ} (hx : 2*x<p) :
    SquareResidues.Hit p x (p/2) := by
  obtain ⟨b,hb,r,ne,eq⟩ := square_target hp hx
  obtain ⟨d,hd,e⟩ := odd_root hp ne
  apply SquareResidues.ratio_hit (b:=b) (d:=d) (j:=d) Fact.out hx (by omega)
    (by omega) hb hd
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul,Nat.cast_add]
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  apply mul_left_cancel₀ h2
  have hh := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨h,hp'⟩ := hh
  have top : 2*(↑(p/2:ℕ):ZMod p)+1=0 := by
    have f := congrArg (fun n : ℕ => (n:ZMod p)) (show 2*(p/2)+1=p by omega)
    push_cast at f
    simpa using f
  have u : (↑(SquareResidues.U d):ZMod p)=(2*(d:ZMod p)+1)*d.centralBinom := by
    simp [SquareResidues.U]
  rw [u]
  change (r:ZMod p)^2 = 2*(x.centralBinom:ZMod p)*↑(SquareResidues.U b) at eq
  linear_combination (d.centralBinom:ZMod p)*e + (d.centralBinom:ZMod p)*eq -
    ((2*(d:ZMod p)+1)*d.centralBinom)*top

theorem both_boundaries (hp : 43≤p) {x : ℕ} (hx : x<p) :
    SquareResidues.Hit p x 0 ∧ SquareResidues.Hit p x (p/2) := by
  by_cases h : 2*x<p
  · exact ⟨boundary_low hp h,boundary_high hp h⟩
  · exact ⟨high_digit_hit hx (by omega) (Or.inl (by omega)),
      high_digit_hit hx (by omega) (Or.inl (by omega))⟩

end SquareSigns
