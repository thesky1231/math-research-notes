import FibRankParameter

/-!
# The independent two-part obstruction

This is the degree constraint of @huynd2210 and @follperson on
Left to Solve (oeis-a010048.R1.H2.R1), rederived here through
the same product identity used for the odd-rank obstruction.
No binomial irreducibility theorem is needed.
-/

namespace FibRoot.Rank

variable {K : Type*} [Field K] {y x : K} {r d h t q : ℕ}

lemma five_power_shape (r : ℕ) :
    ∃ k : ℕ, Odd k ∧ 5^(2^r)=4*2^r*k+1 := by
  induction r with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨k,hk,he⟩ := ih
    refine ⟨k*(2*(2^r*k)+1),hk.mul ⟨_,rfl⟩,?_⟩
    rw [pow_succ (2 : ℕ) r,pow_mul 5,he]
    ring

private lemma sign_iteration (ho : Odd q) (hy : y^q= -y) (t : ℕ) :
    y^(q^t)=(-1)^t*y := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ q,pow_mul,ih,mul_pow,← pow_mul,mul_comm t q,pow_mul,
      ho.neg_one_pow,hy,pow_succ]
    ring

private lemma extra_two (h₂ : (2 : K) ≠ 0)
    (hy : y^(4*2^r)= -1) (hd : 2^r ∣ d) (he : y^(5^d)=y) :
    2*2^r ∣ d := by
  have hn : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : 4*(2:ℕ)^r ≠ 0)] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  obtain ⟨k,hk,hs⟩ := five_power_shape r
  obtain ⟨j,hj⟩ := hd
  have ht : y^(5^(2^r))= -y := by
    rw [hs,pow_succ,pow_mul,hy,hk.neg_one_pow,neg_one_mul]
  have hq : Odd ((5:ℕ)^(2^r)) := (by decide : Odd 5).pow
  rw [hj,pow_mul 5,sign_iteration hq ht] at he
  rcases Nat.even_or_odd j with he'|ho'
  · obtain ⟨z,hz⟩ := he'
    exact ⟨z,by rw [hj,hz];ring⟩
  rw [ho'.neg_one_pow,neg_one_mul] at he
  exact (mul_ne_zero h₂ hn (show (2:K)*y=0 by linear_combination -he)).elim

lemma degree_five (h₂ : (2 : K) ≠ 0)
    (hy : y^(4*2^r)= -1) (he : y^(5^d)=y) : 2*2^r ∣ d := by
  induction r generalizing y with
  | zero => exact extra_two h₂ hy (by simp) he
  | succ r ih =>
    have hs : (y^2)^(4*2^r)= -1 := by
      rw [← pow_mul,show 2*(4*2^r)=4*2^(r+1) by ring,hy]
    have hx : (y^2)^(5^d)=y^2 := by rw [← pow_mul,mul_comm 2,pow_mul,he]
    exact extra_two h₂ hy (by rw [pow_succ'];exact ih hs hx) he

/-- The power-of-two degree constraint for any root of a positive row
over any extension of the field of five elements. -/
theorem five_divides_degree [CharP K 5] (ho : Odd h)
    (hx : P (2*(h*2^r)) x=0) (hx' : x^(5^d)=x) :
    2*2^r ∣ d := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : (5 : K)=0 := by exact_mod_cast (CharP.cast_eq_zero K 5)
  have h₂ : (2 : K) ≠ 0 := by
    intro hn
    exact one_ne_zero (show (1:K)=0 by linear_combination hz-2*hn)
  have ha : (3 : K)+3=1 := by linear_combination hz
  have hb : (3 : K)*3= -1 := by linear_combination 2*hz
  have hq : IsPrimitiveRoot (-(3:K)^2) 1 := by
    rw [show -(3:K)^2=1 by linear_combination -2*hz]
    exact IsPrimitiveRoot.one
  have hpos : 0 < h*2^r := Nat.mul_pos ho.pos (Nat.two_pow_pos _)
  obtain ⟨y,hy,hy',hxy⟩ := row_parameter h₂ hpos ha hb (by decide : Odd 1)
    hq rfl (x:=x) (by simpa using hx)
  rw [pow_one] at hxy
  have hne : 1-x ≠ 0 := by
    intro hh
    rw [← sub_eq_zero.mp hh,eq_div_iff hy',one_mul] at hxy
    exact h₂ (by linear_combination hxy)
  have hye : y=(1+x)/(1-x) := by
    rw [eq_div_iff hne]
    rw [eq_div_iff hy'] at hxy
    linear_combination -hxy
  have he : y^(5^d)=y := by
    rw [hye]
    change iterateFrobenius K 5 d _ = _
    rw [map_div₀,map_add,map_sub,map_one,iterateFrobenius_def,hx']
  have hh : (y^h)^(4*2^r)= -1 := by
    rw [← pow_mul,show h*(4*2^r)=4*(h*2^r) by ring,hy]
  apply degree_five h₂ hh
  rw [← pow_mul,mul_comm h,pow_mul,he]

end FibRoot.Rank
