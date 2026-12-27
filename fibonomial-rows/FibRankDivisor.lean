import FibRankFive
import FibRankTorus
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Combining two residue-degree tests on the original polynomial

The integer lift and coefficient argument follow the formulation of
@huynd2210 and @follperson in the reduction oeis-a010048.R1.H2.R1.
The test at an odd Fibonacci rank supplies the missing odd degree
divisibility for all rows to which its hypotheses apply.

OpenAI Codex assisted with this formalization for @thesky1231.
-/

namespace FibRoot.Rank

open Polynomial Finset

variable {p n h e r t : ℕ} {f g : ℤ[X]}

noncomputable def positiveRow (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (row n i)*X^i

lemma row_data (n : ℕ) :
    (positiveRow n).natDegree=n ∧ (positiveRow n).Monic := by
  have hc (k : ℕ) : (positiveRow n).coeff k = if k ≤ n then row n k else 0 := by
    unfold positiveRow
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have top : (positiveRow n).coeff n = 1 := by rw [hc,if_pos le_rfl,row,diag]; rfl
  have hd : (positiveRow n).natDegree = n := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [hc,if_neg (by omega)]
    exact le_natDegree_of_ne_zero (top ▸ one_ne_zero)
  exact ⟨hd,by rw [Monic,leadingCoeff,hd,top]⟩

def RootTest (p n h : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]
    {x : K} {d : ℕ}, P n x = 0 → x^(p^d)=x → h ∣ d

private lemma P_map {R K : Type*} [CommRing R] [CommRing K] (j : R →+* K) (x : R) (n : ℕ) :
    j (P n x) = P n (j x) := by
  unfold P
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,map_intCast]

private lemma factor_degree [Fact p.Prime] (test : RootTest p n h)
    {F : (ZMod p)[X]} (hi : Irreducible F)
    (hd : F ∣ (positiveRow n).map (Int.castRingHom (ZMod p))) :
    h ∣ F.natDegree := by
  let : Fact (Irreducible F) := ⟨hi⟩
  let K := AdjoinRoot F
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  let : Fintype K := Module.fintypeOfFintype pb.basis
  let : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let x : K := AdjoinRoot.root F
  have hcard : Fintype.card K=p^F.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p),pb.finrank]
    simp [pb,AdjoinRoot.powerBasis_dim]
  have hx : x^(p^F.natDegree) = x := by rw [← hcard]; exact FiniteField.pow_card x
  have hmk : AdjoinRoot.mk F ((positiveRow n).map (Int.castRingHom (ZMod p))) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr hd
  have hx' : P n x = 0 := by
    simpa only [positiveRow,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,map_sum,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
      Int.coe_castRingHom,map_intCast,P,x] using hmk
  let A := AlgebraicClosure K
  let j := algebraMap K A
  let : Algebra (ZMod p) A := (j.comp (algebraMap (ZMod p) K)).toAlgebra
  apply test (x := j x)
  · exact (P_map j x n).symm.trans ((congrArg j hx').trans (map_zero j))
  simpa only [map_pow] using congrArg j hx

lemma residue_degree [Fact p.Prime] (test : RootTest p n h)
    {F : (ZMod p)[X]} (hd : F ∣ (positiveRow n).map (Int.castRingHom (ZMod p))) :
    h ∣ F.natDegree := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => rw [natDegree_zero];exact dvd_zero _
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu];exact dvd_zero _
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha]
    exact dvd_add (factor_degree test hi (dvd_trans (dvd_mul_right _ _) hd))
      (ih (dvd_trans (dvd_mul_left _ _) hd))

theorem degree_of_test [Fact p.Prime] (test : RootTest p n h)
    (hf : f.Monic) (hd : f ∣ positiveRow n) :
    h ∣ f.natDegree := by
  rw [← hf.natDegree_map (Int.castRingHom (ZMod p))]
  apply residue_degree test
  obtain ⟨g,hg⟩ := hd
  rw [hg,Polynomial.map_mul]
  exact dvd_mul_right _ _


lemma test_odd_rank [Fact p.Prime] (hp₅ : p≠5)
    (ho : Odd h) (hd : h ∣ p+1)
    (hz : p ∣ Nat.fib h)
    (hr : ∀ j : ℕ, 0 < j → j < h → ¬p ∣ Nat.fib j)
    (he : 0 < e) (ht : Odd t) (hp : p=4*e*t+1)
    (test : TorusTest p h e) : RootTest p (2*(h*e)) h := by
  intro K _ _ _ _ x d hx hx'
  have h₂ : (2 : K) ≠ 0 := by
    have hp' : 2 < p := by
      have hpos := Nat.mul_pos he ht.pos
      rw [mul_assoc] at hp
      omega
    have hn : ¬p ∣ 2 := fun hv => (not_le.mpr hp') (Nat.le_of_dvd (by decide) hv)
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K p 2).mp hn)
  have h₅ : (5 : K) ≠ 0 := by
    have hn : ¬p ∣ 5 := by
      intro h5
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with hh | hh
      · exact (Fact.out : p.Prime).ne_one hh
      exact hp₅ hh
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K p 5).mp hn)
  have fzero (j : ℕ) : (F j : K)=0 ↔ p ∣ Nat.fib j := by
    rw [F,Int.cast_natCast,CharP.cast_eq_zero_iff K p]
  exact rank_divides_degree ht hp h₂ h₅ he ho hd ((fzero _).mpr hz)
    (fun j hj hl hj' => hr j hj hl ((fzero _).mp hj')) test hx hx'

lemma test_five (r : ℕ) (ho : Odd h) : RootTest 5 (2*(h*2^r)) (2*2^r) := by
  intro K _ _ _ _ x d hx hx'
  exact five_divides_degree ho hx hx'

theorem combine [Fact p.Prime] (ho : Odd h) (r : ℕ)
    (test : RootTest p (2*(h*2^r)) h) : Irreducible (positiveRow (2*(h*2^r))) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hdeg,hm⟩ := row_data (2*(h*2^r))
  have hn : 0 < 2*(h*2^r) := Nat.mul_pos (by decide) (Nat.mul_pos ho.pos (Nat.two_pow_pos _))
  have hne : positiveRow (2*(h*2^r)) ≠ 1 := by intro he; rw [he,natDegree_one] at hdeg;omega
  apply (hm.irreducible_iff_lt_natDegree_lt hne).mpr
  intro f hf hlt hd
  have ha := degree_of_test test hf hd
  have hb := degree_of_test (test_five r ho) hf hd
  have hc : h.Coprime (2*2^r) := by rw [← pow_succ'];exact ho.coprime_two_right.pow_right _
  have hu := hc.mul_dvd_of_dvd_of_dvd ha hb
  rw [Finset.mem_Ioc,hdeg] at hlt
  have hl := Nat.le_of_dvd hlt.1 hu
  rw [mul_left_comm h] at hl
  omega

/-- The odd Fibonacci rank and modulo-five constraints combine to
exclude every nontrivial degree for the given row. -/
theorem two_prime_criterion [Fact p.Prime] (hp₅ : p≠5)
    (ho : Odd h) (hd : h ∣ p+1)
    (hz : p ∣ Nat.fib h)
    (hr : ∀ j : ℕ, 0 < j → j < h → ¬p ∣ Nat.fib j)
    (ht : Odd t) (hp : p=4*2^r*t+1)
    (test : TorusTest p h (2^r)) :
    Irreducible ((positiveRow (2*(h*2^r))).map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (row_data _).2.isPrimitive).mp
  exact combine ho r (test_odd_rank hp₅ ho hd hz hr (Nat.two_pow_pos _) ht hp test)

end FibRoot.Rank
