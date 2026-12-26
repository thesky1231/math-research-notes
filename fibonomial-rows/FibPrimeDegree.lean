import FibDegreeGap
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Prime half-degrees and a Frobenius degree restriction

The degree of every factor is 0 or 1 modulo the multiplicative order
of 5 modulo m. We use the finite-field quotient by an irreducible
divisor to prove this without a choice of splitting field.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

local instance five_prime_aux : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma ratio_order {K : Type*} [Field K] {m : ℕ} [Fact m.Prime]
    (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
    (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) :
    orderOf (x/y) = m ∧ x/y ≠ 0 := by
  have hpos := (Fact.out : m.Prime).pos
  have h := geom_sum₂_mul x y m
  rw [hg,zero_mul] at h
  have he := sub_eq_zero.mp h.symm
  have hy : y ≠ 0 := by
    intro hzero
    rw [hzero,zero_pow hpos.ne'] at he
    exact hxy ⟨eq_zero_of_pow_eq_zero he,hzero⟩
  have hpow : (x/y)^m = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hy)]
  have hne : x/y ≠ 1 := by
    intro hh
    have hx := (div_eq_one_iff_eq hy).mp hh
    rw [hx, geom_sum₂_self] at hg
    exact mul_ne_zero hm (pow_ne_zero _ hy) hg
  refine ⟨orderOf_eq_prime hpow hne, ?_⟩
  intro hz
  rw [hz, zero_pow hpos.ne'] at hpow
  exact zero_ne_one hpow

private lemma order_dvd {K : Type*} [Field K] [Fintype K] {m d : ℕ} [Fact m.Prime]
    (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
    (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) (hcard : Fintype.card K=5^d) :
    orderOf (5 : ZMod m) ∣ d := by
  obtain ⟨ho,hn⟩ := ratio_order hm x y hxy hg
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one (x/y) hn)
  rw [ho,hcard] at hd
  have hmod : 1 ≡ 5^d [MOD m] := (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^d)).mpr hd
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  apply orderOf_dvd_of_pow_eq_one
  simpa using hcast

private lemma irr_order {m : ℕ} [Fact m.Prime] (hm : 10 < m)
    {F A B : (ZMod 5)[X]} (hf : Irreducible F) (hc : IsCoprime A B)
    (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
    orderOf (5 : ZMod m) ∣ F.natDegree := by
  let : Fact (Irreducible F) := ⟨hf⟩
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let : Fintype (AdjoinRoot F) := Module.fintypeOfFintype pb.basis
  let f := AdjoinRoot.mk F
  have hcard : Fintype.card (AdjoinRoot F) = 5^F.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 5), pb.finrank]
    simp [pb,AdjoinRoot.powerBasis_dim]
  have hm' : (m : AdjoinRoot F) ≠ 0 := by
    have hne := ZMod.prime_ne_zero 5 m (by omega)
    have h := (AdjoinRoot.of F).injective.ne hne
    simpa using h
  have hxy : ¬ (f A=0 ∧ f B=0) := by
    rintro ⟨ha,hb⟩
    have h := hc.map f
    rw [ha,hb] at h
    exact not_isCoprime_zero_zero h
  have he : f (∑ i ∈ range m, A^i*B^(m-1-i)) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
  simp only [map_sum,map_mul,map_pow] at he
  exact order_dvd hm' (f A) (f B) hxy he hcard

lemma geom_order {m : ℕ} [Fact m.Prime] (hm : 10 < m)
    {F A B : (ZMod 5)[X]} (hc : IsCoprime A B)
    (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
    orderOf (5 : ZMod m) ∣ F.natDegree := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => rw [natDegree_zero]; exact dvd_zero _
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu]; exact dvd_zero _
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha]
    exact dvd_add (irr_order hm hi hc (dvd_trans (dvd_mul_right _ _) hd))
      (ih (dvd_trans (dvd_mul_left _ _) hd))


private lemma base_root {m : ℕ} (hm : 10 < m) (hp : m.Prime) :
    ∃ r : ZMod 5, r ≠ 0 ∧ r^m=3*(-1)^m := by
  have ho := hp.odd_of_ne_two (by omega)
  rw [ho.neg_one_pow]
  have hfour (r : ZMod 5) (hr : r^4=1) : r^m=r^(m%4) := by
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [pow_add,pow_mul,hr,one_pow,mul_one]
  rw [Nat.odd_iff] at ho
  rcases (show m%4=1 ∨ m%4=3 by omega) with h | h
  · refine ⟨2,by decide,?_⟩
    rw [hfour 2 (by decide),h]
    decide
  refine ⟨3,by decide,?_⟩
  rw [hfour 3 (by decide),h]
  decide

/-- Over the five-element field there is just one exceptional linear
factor. All the other degrees are multiples of the indicated order. -/
theorem degree_restriction {m : ℕ} (hm : 10 < m) (hp : m.Prime)
    {f g : ℤ[X]} (hfg : Q m=f*g) :
    orderOf (5 : ZMod m) ∣ f.natDegree ∨ orderOf (5 : ZMod m) ∣ (f.natDegree-1) := by
  let : Fact m.Prime := ⟨hp⟩
  obtain ⟨r,hr,he⟩ := base_root hm hp
  let A := (X-C 2 : (ZMod 5)[X])
  let B := C r * (X-C (-2) : (ZMod 5)[X])
  have hc : IsCoprime A B := by
    unfold A B
    rw [isCoprime_mul_unit_left_right (hr.isUnit.map C)]
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact (by decide : (2 : ZMod 5)-(-2) ≠ 0).isUnit
  have hne : A-B ≠ 0 := by
    intro hz
    have h := congrArg (Polynomial.eval (-2)) (sub_eq_zero.mp hz)
    simp [A,B] at h
    revert h
    decide
  have hlin : (A-B).natDegree ≤ 1 := by
    apply le_trans (natDegree_sub_le _ _)
    unfold A B
    apply max_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  have hsub : red5 f ∣ A^m-B^m := by
    unfold A B
    rw [mul_pow, ← map_pow, he]
    apply dvd_trans _ (shape_five m)
    rw [hfg,map_mul]
    exact dvd_mul_right _ _
  rw [← geom_sum₂_mul] at hsub
  obtain ⟨u,v,hu,hv,hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hsub
  obtain ⟨hd,_,hne'⟩ := factor_degree_five hfg
  rw [hprod] at hne' hd
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hd
  have hv' := (natDegree_le_of_dvd hv hne).trans hlin
  have hu' := geom_order hm hc hu
  rcases (show v.natDegree = 0 ∨ v.natDegree = 1 by omega) with hv₀ | hv₁
  · exact Or.inl (by rw [← hd,hv₀,Nat.add_zero]; exact hu')
  exact Or.inr (by rw [← hd,hv₁,Nat.add_sub_cancel]; exact hu')

/-- A monic product with a degree-one integral factor has an integer
root. Compare the lifting argument in the signed-root reduction
oeis-a010048.R2.H3.R1.H1.R1 by @science-prince. -/
lemma degree_at_least_two {m : ℕ} (hm : 2 ≤ m) {f g : ℤ[X]}
    (hfg : Q m=f*g) (hf : ¬IsUnit f) : 2 ≤ f.natDegree := by
  have hpos := natDegree_pos_of_not_isUnit_of_dvd_monic (Q_monic m).1 hf
    (show f ∣ Q m from ⟨g,hfg⟩)
  by_contra! hlt
  have h1 : f.natDegree = 1 := by omega
  have he : f.coeff 1 * g.leadingCoeff = 1 := by
    rw [← h1, ← leadingCoeff, ← leadingCoeff_mul, ← hfg, (Q_monic _).1.leadingCoeff]
  let a := -g.leadingCoeff * f.coeff 0
  have ha : f.eval a = 0 := by
    rw [eval_eq_sum_range,h1,sum_range_succ,sum_range_one]
    simp only [pow_zero,mul_one,pow_one]
    unfold a
    linear_combination -(f.coeff 0)*he
  apply no_integer_root m hm a
  rw [hfg,eval_mul,ha,zero_mul]

theorem degree_lower {m : ℕ} (hm : 10 < m) (hp : m.Prime)
    {f g : ℤ[X]} (hfg : Q m=f*g) (hf : ¬IsUnit f) :
    orderOf (5 : ZMod m) ≤ f.natDegree := by
  have h := degree_at_least_two (by omega) hfg hf
  rcases degree_restriction hm hp hfg with a | a
  · exact Nat.le_of_dvd (by omega) a
  exact (Nat.le_of_dvd (by omega) a).trans (Nat.sub_le _ _)

/-- Index at most two is sufficient. -/
theorem prime_irreducible {m : ℕ} (hm : 11 < m) (hp : m.Prime)
    (ho : m - 1 ≤ 2 * orderOf (5 : ZMod m)) : Irreducible (Q m) := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [(Q_monic _).2];omega), ?_⟩
  intro f g h
  by_contra! hnu
  have h' := h.trans (mul_comm _ _)
  have h₁ := degree_at_least_two (by omega) h hnu.1
  have h₂ := degree_at_least_two (by omega) h' hnu.2
  have hl := degree_lower (by omega) hp h hnu.1
  have hr := degree_lower (by omega) hp h' hnu.2
  have h3 : ¬3 ∣ m := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hx | hx <;> omega
  have hgap := degree_gap (by omega) h3 h h₁ h₂
  unfold evenCount at hgap
  omega

theorem prime_irreducible_rat {m : ℕ} (hm : 11 < m) (hp : m.Prime)
    (ho : m - 1 ≤ 2 * orderOf (5 : ZMod m)) :
    Irreducible ((Q m).map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (Q_monic _).1.isPrimitive).mp
    (prime_irreducible hm hp ho)

end FibRoot.Triples.Gap
