import FibPrimeFamilies
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The extra power of two in the degree

The proof uses the norm of a power of the Mobius parameter in a finite
field extension. The binomial induction and the power-basis norm shift
adapt @follperson's work in reduction R2.H3.R1 and its H2 proof for
oeis-a010048. The norm character is retained as well as the degree.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset Module IntermediateField

local instance five_for_degree : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma norm_sign {c : ZMod 5} (hc : c^2 = -1) (k : ℕ) :
    ((-1)^k * (-c))^2 = -1 := by
  rw [mul_pow, neg_sq, ← pow_mul, mul_comm k 2, pow_mul, neg_sq,
    one_pow,one_pow,one_mul,hc]

private lemma root_norm {K : Type*} [Field K] [Algebra (ZMod 5) K] {z : K}
    {c : ZMod 5} (hc : c^2 = -1) (r : ℕ)
    (hz : minpoly (ZMod 5) z = X^(2^r)-C c) (hi : IsIntegral (ZMod 5) z) :
    (Algebra.norm (ZMod 5) (AdjoinSimple.gen (ZMod 5) z))^2 = -1 := by
  rw [← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_dim, adjoin.powerBasis_gen, minpoly_gen, hz, natDegree_X_pow_sub_C]
  have hcoeff : (X^(2^r)-C c).coeff 0 = -c := by
    simp [coeff_X_pow, show ¬ (0=(2:ℕ)^r) by positivity]
  rw [hcoeff]
  exact norm_sign hc _

/-- Source for the binomial induction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.lean -/
theorem binomial_power {c : ZMod 5} (hc : c^2 = -1) (r : ℕ) :
    Irreducible (X^(2^r) - C c) := by
  induction r with
  | zero => simpa using irreducible_X_sub_C c
  | succ r ih =>
    rw [pow_succ']
    apply X_pow_mul_sub_C_irreducible ih
    intro E _ _ x hx
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro y hy
    have hint : IsIntegral (ZMod 5) x := minpoly.ne_zero_iff.mp (by rw [hx];exact ih.ne_zero)
    have h := root_norm hc r hx hint
    rw [← hy, map_pow] at h
    exact (show ∀ t : ZMod 5, (t^2)^2 ≠ -1 by decide) _ h

private lemma odd_preserves_square {b : ℕ} (hb : Odd b) (t : ZMod 5) :
    (t^2)^b=t^2 := by
  rcases (show ∀ z : ZMod 5, z^2 = 0 ∨ z^2 = 1 ∨ z^2 = -1 by decide) t with h | h | h
  · rw [h,zero_pow (by obtain ⟨k,hk⟩ := hb; omega : b ≠ 0)]
  · rw [h,one_pow]
  rw [h,hb.neg_one_pow]

theorem extension_character {K : Type*} [Field K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {c : ZMod 5} (hc : c^2 = -1)
    {r b : ℕ} (hb : Odd b) {z : K}
    (h : z ^ (2^r*b) = algebraMap (ZMod 5) K c) :
    ∃ k : ℕ, finrank (ZMod 5) K = 2^r*k ∧ (Algebra.norm (ZMod 5) z)^2=(-1)^k := by
  let y := z^b
  have hy : y^(2^r) = algebraMap (ZMod 5) K c := by
    unfold y
    rw [← pow_mul, mul_comm b, h]
  have hm : minpoly (ZMod 5) y = X^(2^r)-C c := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (binomial_power hc r)
    · rw [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]
    exact monic_X_pow_sub_C c (by positivity)
  have hi : IsIntegral (ZMod 5) y := minpoly.ne_zero_iff.mp (by
    rw [hm]
    exact (binomial_power hc r).ne_zero)
  refine ⟨finrank (ZMod 5)⟮y⟯ K, ?_, ?_⟩
  · have hx := finrank_mul_finrank (ZMod 5) (ZMod 5)⟮y⟯ K
    rw [adjoin.finrank hi,hm,natDegree_X_pow_sub_C] at hx
    exact hx.symm
  have hnorm := root_norm hc r hm hi
  calc
    _ = ((Algebra.norm (ZMod 5) z)^2)^b := (odd_preserves_square hb _).symm
    _ = (Algebra.norm (ZMod 5) y)^2 := by unfold y; rw [map_pow,← pow_mul,mul_comm, pow_mul]
    _ = _ := by
      rw [Algebra.norm_eq_norm_adjoin, ← pow_mul, mul_comm _ 2, pow_mul, hnorm]


/-- Source for the determinant identity:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H2.lean -/
private lemma norm_shift {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (b : PowerBasis K L) (a : K) :
    Algebra.norm K (algebraMap K L a - b.gen) = (minpoly K b.gen).eval a := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

private lemma monic_character {r b : ℕ} (hb : Odd b) {c : ZMod 5} (hc : c^2 = -1)
    {F : (ZMod 5)[X]} (hm : F.Monic) (hf : Irreducible F)
    (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
    ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
  let : Fact (Irreducible F) := ⟨hf⟩
  let K := AdjoinRoot F
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let : Module.Finite (ZMod 5) K := pb.finite
  let x := (AdjoinRoot.mk F) (X-C 2)
  let y := (AdjoinRoot.mk F) (X-C (-2))
  have he := AdjoinRoot.mk_eq_zero.mpr hd
  rw [map_sub,map_pow,map_mul,map_pow,AdjoinRoot.mk_C,sub_eq_zero] at he
  have hy : y ≠ 0 := by
    intro hz
    change x^(2^r*b) = _ * y^(2^r*b) at he
    have hm' : 2^r*b ≠ 0 := by
      obtain ⟨k, hk⟩ := hb
      rw [hk]
      positivity
    rw [hz, zero_pow hm',mul_zero] at he
    have hx : x=0 := eq_zero_of_pow_eq_zero he
    have hcop : IsCoprime (X-C 2 : (ZMod 5)[X]) (X-C (-2)) :=
      isCoprime_X_sub_C_of_isUnit_sub (by decide : (2 : ZMod 5)-(-2) ≠ 0).isUnit
    have h := hcop.map (AdjoinRoot.mk F)
    change IsCoprime x y at h
    rw [hx,hz] at h
    exact not_isCoprime_zero_zero h
  have heq : (x/y)^(2^r*b) = algebraMap (ZMod 5) K c := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy),AdjoinRoot.algebraMap_eq]
    exact he
  obtain ⟨k,hk,hNk⟩ := extension_character hc hb heq
  refine ⟨k,?_,?_⟩
  · have hdim : finrank (ZMod 5) K = F.natDegree :=
      pb.finrank.trans (AdjoinRoot.powerBasis_dim hf.ne_zero)
    exact hdim.symm.trans hk
  have hx : Algebra.norm (ZMod 5) (x*y) = F.eval 2 * F.eval (-2) := by
    have h1 := norm_shift pb 2
    have h2 := norm_shift pb (-2)
    have hmin : minpoly (ZMod 5) pb.gen = F :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
    rw [hmin] at h1 h2
    have he : x*y = (algebraMap (ZMod 5) K 2 - pb.gen) *
        (algebraMap (ZMod 5) K (-2) - pb.gen) := by
      unfold x y pb K
      rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.algebraMap_eq,map_sub, map_sub,
        AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      ring
    rw [he,map_mul,h1,h2]
  have hy' : Algebra.norm (ZMod 5) y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have hsq := (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _ hy'
  rw [← hx,show x*y=x/y*y^2 by field_simp,map_mul,map_pow,mul_pow,hsq,mul_one]
  exact hNk

private lemma irreducible_character {r b : ℕ} (hb : Odd b)
    {c : ZMod 5} (hc : c^2 = -1)
    {F : (ZMod 5)[X]} (hf : Irreducible F)
    (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
    ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
  let z := F.leadingCoeff⁻¹
  have hz : z ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hu : IsUnit (C z) := hz.isUnit.map C
  have ha := associated_mul_unit_right F (C z) hu
  have hm : (F*C z).Monic := monic_mul_leadingCoeff_inv hf.ne_zero
  obtain ⟨k,hk,hk'⟩ :=
    monic_character hb hc hm (ha.irreducible hf) (dvd_trans ha.dvd' hd)
  refine ⟨k,?_,?_⟩
  · simpa only [natDegree_mul hf.ne_zero hu.ne_zero,natDegree_C,Nat.add_zero] using hk
  rw [eval_mul,eval_mul,eval_C,eval_C] at hk'
  have hzz := (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) z hz
  rw [← hk',show F.eval 2 * z * (F.eval (-2)*z) = (F.eval 2 * F.eval (-2)) * z^2 by ring,
    mul_pow _ (z^2), hzz, mul_one]


lemma divisor_character {r b : ℕ} (hb : Odd b) {c : ZMod 5} (hc : c^2 = -1)
    {F : (ZMod 5)[X]} (hf : F ≠ 0)
    (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
    ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    have hdeg := natDegree_eq_zero_of_isUnit hu
    refine ⟨0, by simp [hdeg], ?_⟩
    have h := eq_C_of_natDegree_eq_zero hdeg
    have h₀ : u.coeff 0 ≠ 0 := by intro h'; rw [h',C_0] at h; exact hf h
    rw [h, eval_C,eval_C,←sq,pow_zero]
    exact (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _ h₀
  | mul a i ha hi ih =>
    obtain ⟨k,hd₁,hk⟩ := irreducible_character hb hc hi (dvd_trans (dvd_mul_right _ _) hd)
    obtain ⟨j,hd₂,hj⟩ := ih ha (dvd_trans (dvd_mul_left _ _) hd)
    refine ⟨k+j,?_,?_⟩
    · rw [natDegree_mul hi.ne_zero ha, hd₁, hd₂, Nat.mul_add]
    rw [eval_mul,eval_mul,mul_mul_mul_comm,mul_pow,hk,hj,pow_add]

/-- The precise power-of-two degree obstruction including its norm sign. -/
theorem degree_character {r b m : ℕ} (hm : m = 2^r*b) (hb : Odd b)
    {f g : ℤ[X]} (hfg : Q m=f*g) :
    ∃ k : ℕ, f.natDegree = 2^r*k ∧
      (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = (-1)^k := by
  obtain ⟨hd,_,hn⟩ := factor_degree_five hfg
  have hdiv : red5 f ∣ red5 (Q m) := by rw [hfg,map_mul]; exact dvd_mul_right _ _
  have h := dvd_trans hdiv (shape_five m)
  have hc : (3*(-1 : ZMod 5)^m)^2 = -1 := by
    rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow]
    decide
  rw [hm] at h hc
  rw [← hd,eval_norm_five]
  exact divisor_character hb hc hn h

theorem strong_divisibility {r b m u E t : ℕ} (hm : 10 < m) (he : m = 2^r*b) (hb : Odd b)
    {f g : ℤ[X]} (hfg : Q m=f*g) (anchor : EvenSide (Phi f) u E t) :
    2^(r+1) ∣ f.natDegree := by
  have hsq := odd_index_square hm hfg anchor
  obtain ⟨k,hk,h⟩ := degree_character he hb hfg
  rw [hsq] at h
  rcases Nat.even_or_odd k with ho | ho
  · obtain ⟨z,hz⟩ := ho
    exact ⟨z,by rw [hk,hz,pow_succ];ring⟩
  rw [ho.neg_one_pow] at h
  exact (by decide : (1 : ZMod 5) ≠ -1) h |>.elim

end FibRoot.Triples.Gap
