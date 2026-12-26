import A232898

/-!
# A multiplicative character criterion for complete prime-square coverage

The hypotheses are finite sums over the prime field. The paper supplies
their estimates by the Weil bound. This file gives the complete transfer
from those estimates to Sun's interval.
-/
noncomputable section
open Finset ZMod Nat
open SquareSigns
namespace OrderBridge

variable {p : ℕ} [Fact p.Prime]

def Full (p : ℕ) : Prop :=
  ∀ r : ℕ, r<p^2 → ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧
    (centralBinom k+k) % (p^2) = r

/-- The nonzero candidates hit the subgroup of q-th roots of unity
after any nonzero scaling. -/
def AllCosets (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ y : ℕ, 2*y<p → ∀ c : ZMod p, c≠0 →
    ∃ d : ℕ, 2*d<p ∧ d≠y ∧ (candidate c y d)^q=1

lemma order_positive (hp : 43≤p) : 0 < orderOf (16:ZMod p) := by
  have ne : (16:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<16) (by omega : 16<p)
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p-1,by omega,ZMod.pow_card_sub_one_eq_one ne⟩)

lemma order_small (hp : 43≤p) : orderOf (16:ZMod p) ≤ p/2 := by
  have h16 : (16:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<16) (by omega : 16<p)
  have sq : IsSquare (16:ZMod p) := ⟨4,by norm_num⟩
  have g := (FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n];omega) h16).mp sq
  rw [ZMod.card] at g
  exact orderOf_le_of_pow_eq_one (by omega) g

lemma represented {x y : ℕ} (hx : 2*x<p) (hy : 2*y<p)
    {z : ZMod p} {d b j : ℕ} (hd : 2*d<p) (hb : 2*b+1<p) (hj : 2*j+1<p)
    (hz : z=candidate (x.centralBinom:ZMod p) y d)
    (pair : W p b = z * W p j) :
    SquareResidues.Hit p x y := by
  have c := mul_ne_zero (central_unit (p:=p) hd) (central_unit hx)
  apply SquareResidues.ratio_hit (d:=d) (b:=b) (j:=j) Fact.out hx (by omega) hd hb hj
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  rw [hz] at pair
  change (↑(SquareResidues.U b) : ZMod p) =
    (((d:ZMod p)-y)/(↑(centralBinom d)*centralBinom x))*↑(SquareResidues.U j) at pair
  rw [pair,mul_right_comm _ (↑(SquareResidues.U j):ZMod p)
    ((centralBinom d:ZMod p)*centralBinom x),div_mul_cancel₀ _ c]
  ring

theorem full_of_cosets (hp : 43≤p)
    (all : AllCosets p (orderOf (16:ZMod p))) : Full p := by
  have prime : p.Prime := Fact.out
  have h4 : (4:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<4) (by omega : 4<p)
  let h := p/2
  have hh : 2*h+1=p := by
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    dsimp [h];omega
  let kappa := -(h.centralBinom:ZMod p)/4
  have nz : kappa≠0 := div_ne_zero (neg_ne_zero.mpr (central_unit (by omega))) h4
  intro r hr
  let x := r%p
  let y := r/p
  have hx : x<p := Nat.mod_lt _ prime.pos
  have hy : y<p := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by rwa [←pow_two])
  have hit : SquareResidues.Hit p x y := by
    by_cases high : p≤2*x ∨ p≤2*y
    · exact high_digit_hit hx hy high
    have hl : 2*x<p := by omega
    have hm : 2*y<p := by omega
    let c := (x.centralBinom:ZMod p)*kappa
    have nc : c≠0 := mul_ne_zero (central_unit hl) nz
    obtain ⟨d,hd,dne,pow⟩ := all y hm c nc
    let z := candidate c y d
    have nod := candidate_nonzero nc hd hm dne
    let q := orderOf (16:ZMod p)
    have nq : NeZero q := ⟨(order_positive hp).ne'⟩
    obtain ⟨j,jq,ej⟩ := (IsPrimitiveRoot.orderOf (16:ZMod p)).eq_pow_of_pow_eq_one
      (show (z⁻¹)^q=1 by rw [inv_pow,pow,inv_one])
    have jh : j<h := jq.trans_le (order_small hp)
    have ref := W_reflect hh j jh
    rw [ej] at ref
    have idn : kappa*z=candidate (x.centralBinom:ZMod p) y d := by
      unfold z candidate c
      rw [←mul_assoc,←div_div]
      exact mul_div_cancel₀ _ nz
    apply represented (z:=kappa*z) (b:=h-1-j) (j:=j) hl hm hd (by omega) (by omega) idn
    change z ≠ 0 at nod
    calc
      _ = (z/4) * (4*z⁻¹*W p (h-1-j)) := by field_simp
      _ = _ := by rw [ref]; unfold kappa;ring
  unfold SquareResidues.Hit x y at hit
  rwa [Nat.mod_add_div] at hit

def TransferBound (p : ℕ) [Fact p.Prime] (B : ℝ) : Prop :=
  ∀ y : ℕ, 2*y<p → ∀ c : ZMod p, c≠0 →
    ∀ χ : DirichletCharacter ℂ p, χ≠1 →
      ‖∑ d ∈ Finset.range (p/2+1), χ (candidate c y d)‖ ≤ B

open scoped Classical in
def principalPowers (p q : ℕ) := (univ : Finset (DirichletCharacter ℂ p)).filter fun χ => χ^q=1

omit [Fact p.Prime] in
lemma pp_mem {q : ℕ} {χ : DirichletCharacter ℂ p} :
    χ∈principalPowers p q ↔ χ^q=1 := by simp [principalPowers]

lemma total_char (p : ℕ) [Fact p.Prime] :
    Fintype.card (DirichletCharacter ℂ p) = p-1 := by
  rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_prime Fact.out

lemma principal_count {q : ℕ} (pos : 0<q) (prim : IsPrimitiveRoot (16:ZMod p) q) :
    (principalPowers p q).card = q := by
  classical
  have nz : NeZero q := ⟨pos.ne'⟩
  have pp : p.Prime := Fact.out
  have card : ({z : ZMod p | z^q=1} : Finset (ZMod p)).card=q := by
    have he : ({z : ZMod p | z^q=1} : Finset (ZMod p)) =
        Polynomial.nthRootsFinset q (1:ZMod p) := by
      ext z; simp [Polynomial.mem_nthRootsFinset pos]
    rw [he,prim.card_nthRootsFinset]
  have one (χ : DirichletCharacter ℂ p) : (∑ z : ZMod p, χ (z^q)) =
      if χ^q=1 then ((p-1:ℕ):ℂ) else 0 := by
    simp_rw [map_pow,←MulChar.pow_apply' χ pos.ne']
    split
    · rename_i e
      rw [e,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,Nat.totient_prime pp]
    · exact MulChar.sum_eq_zero_of_ne_one (by assumption)
  have eq : ((principalPowers p q).card : ℂ)*((p-1:ℕ):ℂ)=(q:ℂ)*((p-1:ℕ):ℂ) := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ p, ∑ z : ZMod p, χ (z^q) := by
        simp_rw [one]
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        congr 2
        apply congrArg Finset.card
        ext χ
        simp [principalPowers]
      _ = _ := by
        rw [sum_comm]
        simp_rw [DirichletCharacter.sum_characters_eq ℂ, Nat.totient_prime pp]
        rw [←sum_filter,sum_const,nsmul_eq_mul,card]
  have pp2 := pp.two_le
  have n : ((p-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : p-1≠0)
  exact_mod_cast mul_right_cancel₀ n eq



lemma power_sum_candidate {q : ℕ} (hp : 43≤p)
    (χ : DirichletCharacter ℂ p) (hc : χ^q=1)
    {c : ZMod p} (nz : c≠0) {y : ℕ} (hy : 2*y<p) :
    (∑ d ∈ Finset.range (p/2+1), (χ^q) (candidate c y d)) = (↑(p/2:ℕ) : ℂ) := by
  have odd := (Fact.out : p.Prime).eq_two_or_odd
  have ho : p%2=1 := odd.resolve_left (by omega)
  have mem : y∈Finset.range (p/2+1) := mem_range.mpr (by omega)
  rw [hc,←add_sum_erase _ _ mem]
  rw [show candidate c y y=0 by simp [candidate],MulChar.map_zero,zero_add]
  calc
    _ = ∑ _ ∈ (Finset.range (p/2+1)).erase y, (1:ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨ne,mem'⟩ := mem_erase.mp hi
      have lt := mem_range.mp mem'
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (candidate_nonzero nz (by omega) hy ne))
    _ = (↑(p/2:ℕ):ℂ) := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem mem,card_range];simp

theorem cosets_of_character_bound {q : ℕ} (hp : 43≤p) (nq : 0<q)
    (prim : IsPrimitiveRoot (16:ZMod p) q) {B : ℝ}
    (bound : TransferBound p B)
    (short : ((↑(p-1-q:ℕ):ℝ))*B < (q:ℝ)*(↑(p/2:ℕ):ℝ)) :
    AllCosets p q := by
  classical
  intro y hy c nz
  by_contra! miss
  let S := Finset.range (p/2+1)
  let f := fun χ : DirichletCharacter ℂ p => ∑ d ∈ S, (χ^q) (candidate c y d)
  have zero : ∑ χ, f χ = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro d hd
    have neq : (candidate c y d)^q ≠ 1 := by
      by_cases de : d=y
      · subst d;simp [candidate,nq.ne']
      obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      have := mem_range.mp hd
      exact miss d (by omega) de
    simp_rw [MulChar.pow_apply' _ nq.ne',← map_pow]
    exact DirichletCharacter.sum_characters_eq_zero ℂ neq
  let D := principalPowers p q
  have card : D.card=q := principal_count nq prim
  have sub : D⊆univ := subset_univ _
  have dsum : ∑ χ ∈ D, f χ = (q:ℂ)*(↑(p/2:ℕ):ℂ) := by
    calc
      _ = ∑ _ ∈ D, (↑(p/2:ℕ):ℂ) := by
        refine sum_congr rfl fun χ hχ => ?_
        exact power_sum_candidate hp χ (pp_mem.mp hχ) nz hy
      _ = _ := by rw [sum_const,nsmul_eq_mul,card]
  have rem : ∑ χ ∈ univ \ D, f χ = -((q:ℂ)*(↑(p/2:ℕ):ℂ)) := by
    have eq := sum_sdiff sub (f:=f)
    rw [zero,dsum] at eq
    exact eq_neg_of_add_eq_zero_left eq
  have upper : ‖∑ χ ∈ univ \ D, f χ‖ ≤ ((↑(p-1-q:ℕ):ℝ))*B := by
    calc
      _ ≤ ∑ χ ∈ univ \ D, ‖f χ‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ univ \ D, B := by
        refine sum_le_sum fun χ hχ => ?_
        apply bound y hy c nz (χ^q)
        intro h
        exact (mem_sdiff.mp hχ).2 (pp_mem.mpr h)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Finset.card_univ,total_char,card]
  rw [rem,norm_neg,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at upper
  exact (not_le.mpr short) upper

theorem full_of_characters (hp : 43≤p) {B : ℝ}
    (bound : TransferBound p B)
    (short : (↑(p-1-orderOf (16:ZMod p):ℕ):ℝ)*B <
      (orderOf (16:ZMod p):ℝ)*(↑(p/2:ℕ):ℝ)) :
    Full p :=
  full_of_cosets hp (cosets_of_character_bound hp (order_positive hp)
    (IsPrimitiveRoot.orderOf _) bound short)

end OrderBridge
