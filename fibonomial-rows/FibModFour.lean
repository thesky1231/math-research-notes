import FibSplit
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A mod-four obstruction to common factors in a reduction

If FG = A²+B² and A,B are coprime modulo two, the reductions of F,G
are coprime. The proof lifts any putative common irreducible polynomial
and uses divisibility by four inside the integer polynomial ring.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

lemma lift (p : (ZMod 2)[X]) : ∃ q : ℤ[X], red q = p :=
  Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective p

lemma red_two : red (2 : ℤ[X]) = 0 := by
  rw [map_ofNat]
  exact CharTwo.two_eq_zero

private lemma lift_dvd {d f : ℤ[X]} (h : red d ∣ red f) :
    ∃ a b : ℤ[X], f = d*a + 2*b := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,ha⟩ := lift p
  have hz : red (f-d*a) = 0 := by rw [map_sub,map_mul,ha,hp,sub_self]
  obtain ⟨b,hb⟩ := red_zero_dvd hz
  rw [map_ofNat] at hb
  exact ⟨a,b,by linear_combination hb⟩

private lemma lift_halves {d X Y Z : ℤ[X]} (h : 2*X = d*Y + 4*Z)
    (hd : red d ≠ 0) : red d ∣ red X := by
  have hz := congrArg red h
  rw [show (4 : ℤ[X]) = 2 * 2 by norm_num,
    map_add, map_mul, map_mul, map_mul, map_mul, red_two, zero_mul, zero_mul,
    zero_mul, add_zero] at hz
  have hy := (mul_eq_zero.mp hz.symm).resolve_left hd
  obtain ⟨k,hk⟩ := red_zero_dvd hy
  rw [map_ofNat] at hk
  have hx : X = d*k + 2*Z := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [h,hk]
    ring
  rw [hx, map_add,map_mul,map_mul,red_two,zero_mul,add_zero]
  exact dvd_mul_right _ _

theorem mod_four_coprime {A B F G : ℤ[X]} (eq : F*G = A^2+B^2)
    (cop : IsCoprime (red A) (red B)) (nonzero : red A + red B ≠ 0) :
    IsCoprime (red F) (red G) := by
  have hred : red F * red G = (red A + red B)^2 := by
    rw [← map_mul,eq,map_add,map_pow,map_pow,CharTwo.add_sq]
  apply isCoprime_of_prime_dvd (by
    rintro ⟨hf,_⟩
    rw [hf,zero_mul] at hred
    exact nonzero (eq_zero_of_pow_eq_zero hred.symm))
  intro D prime hF hG
  have hsum : D ∣ red (A+B) := by
    rw [map_add]
    apply prime.dvd_of_dvd_pow (n := 2)
    rw [← hred]
    exact dvd_mul_of_dvd_left hF _
  obtain ⟨d,hd⟩ := lift D
  rw [← hd] at hF hG hsum
  obtain ⟨a,b,hf⟩ := lift_dvd hF
  obtain ⟨c,e,hg⟩ := lift_dvd hG
  obtain ⟨u,v,hs⟩ := lift_dvd hsum
  have calcH : 2*(A*B) =
      d * (d*(u^2-a*c)+4*u*v-2*(a*e+b*c)) + 4*(v^2-b*e) := by
    calc
      _ = (A+B)^2 - F*G := by rw [eq]; ring
      _ = _ := by rw [hf,hg,hs]; ring
  have hprod := lift_halves calcH (by rw [hd]; exact prime.ne_zero)
  rw [hd,map_mul] at hprod
  rw [hd,map_add] at hsum
  apply prime.not_isUnit
  rcases prime.dvd_or_dvd hprod with ha | hb
  · exact cop.isUnit_of_dvd' ha ((dvd_add_right ha).mp hsum)
  exact cop.isUnit_of_dvd' ((dvd_add_left hb).mp hsum) hb

lemma S_degree : ((X + X^2 : (ZMod 2)[X])).natDegree ≠ 0 := by
  intro h
  have he := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) (eq_C_of_natDegree_eq_zero h)
  simp [coeff_add, coeff_X_pow] at he

theorem coprime_before_comp {f g z : (ZMod 2)[X]} (hz : z.natDegree ≠ 0)
    (h : IsCoprime (f.comp z) (g.comp z)) : IsCoprime f g := by
  apply isCoprime_of_prime_dvd (by
    rintro ⟨rfl,rfl⟩
    rw [zero_comp] at h
    exact not_isCoprime_zero_zero h)
  intro d hd hf hg
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  rw [hu,hv,mul_comp,mul_comp] at h
  have hu' := h.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _)
  have he := natDegree_eq_zero_of_isUnit hu'
  rw [natDegree_comp] at he
  have hdeg := (mul_eq_zero.mp he).resolve_right hz
  apply hd.not_isUnit
  rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hd.ne_zero, hdeg]
  rfl


/-- The symmetric sum of powers descends from Y to Y+Y². -/
lemma symmetric_pair (n : ℕ) :
    ∃ R : (ZMod 2)[X], R.comp (X+X^2) = X^n + (1+X)^n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by rw [pow_zero,pow_zero,CharTwo.add_self_eq_zero,zero_comp]⟩
  | one =>
    refine ⟨1, ?_⟩
    rw [pow_one,pow_one,one_comp,← add_assoc,add_comm X,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  | more n h₁ h₂ =>
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    refine ⟨v+X*u, ?_⟩
    rw [add_comp,mul_comp,X_comp,hu,hv]
    have he : (X : (ZMod 2)[X])+(1+X) = 1 := by
      rw [← add_assoc,add_comm X,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    calc
      _ = (X+(1+X)) * (X^(n+1)+(1+X)^(n+1)) - X*(1+X)*(X^n+(1+X)^n) := by
        rw [he,one_mul,CharTwo.sub_eq_add]
        ring
      _ = _ := by ring

lemma frobenius_sum (X Y : (ZMod 2)[X]) (r : ℕ) : (X+Y)^(2^r) = X^(2^r)+Y^(2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (2 : ℕ) r, pow_mul, pow_mul X (2^r) 2, pow_mul Y (2^r) 2,
      ih, CharTwo.add_sq]

/-- Every normalized factor at the even center has reduction of degree
divisible by 2e, when e = 2^r divides the even multiplicity E. -/
theorem normalized_degree_dvd {F G A B : ℤ[X]} {E r : ℕ}
    (h : F.comp (X+X^2) * G.comp (X+X^2) = A^2+B^2)
    (ha : red A = X^E) (hb : red B = (1+X)^E) (hE : 0 < E) (hr : 2^r ∣ E) :
    2 * 2^r ∣ (red F).natDegree := by
  have hc : IsCoprime (red A) (red B) := by
    rw [ha,hb]
    have hlin : IsCoprime (X : (ZMod 2)[X]) (1+X) := ⟨-1,1,by ring⟩
    exact hlin.pow_left.pow_right
  have hz : red A + red B ≠ 0 := by
    intro hh
    rw [ha,hb] at hh
    have he := congrArg (Polynomial.eval 0) hh
    simp [hE.ne'] at he
  have hcop := mod_four_coprime h hc hz
  rw [red_comp,red_comp,map_add,map_pow,red_X] at hcop
  have hbase := coprime_before_comp S_degree hcop
  have hred := congrArg red h
  rw [map_mul,red_comp,red_comp,map_add,map_pow,red_X,← mul_comp,
    map_add,map_pow,map_pow,ha,hb,← CharTwo.add_sq] at hred
  obtain ⟨t,ht⟩ := hr
  obtain ⟨P,hP⟩ := symmetric_pair t
  have hpower : red F * red G = P^(2*2^r) := by
    apply comp_injective S_degree
    rw [hred, pow_comp,hP,ht,mul_comm (2^r) t,
      pow_mul X t (2^r),pow_mul (1+X : (ZMod 2)[X]) t (2^r),← frobenius_sum,
      ← pow_mul,mul_comm (2^r) 2]
  obtain ⟨D, hD⟩ := exists_associated_pow_of_mul_eq_pow' hbase hpower
  obtain ⟨u, hu⟩ := hD
  rw [← hu]
  by_cases hd : D^(2*2^r) = 0
  · rw [hd, zero_mul, natDegree_zero]
    exact dvd_zero _
  rw [natDegree_mul hd u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit,
    Nat.add_zero,natDegree_pow]
  exact dvd_mul_right _ _

end FibRoot.Triples.Gap
