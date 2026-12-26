import Mathlib

/-!
# Almost all residues in Sun's interval for prime squares

A232898, part (i), first assertion. https://oeis.org/A232898

For each prime p let M be the number of residues modulo p² omitted by
C(2k,k)+k with k ≥ 1 and 2k ≤ p⁴+6. We prove M⁴ ≤ 21000 p⁷, hence
M/p² tends to zero along primes. A separate bound holds for every fixed
units digit. The estimate allows exceptions. Sun's assertion M = 0 remains open.

The proof uses an adjacent-digit ratio with a carry at the third digit,
then controls the missing residues by an elementary Kloosterman sum bound.

The second part proves a bound for the number of distinct candidate
ratios, a square-class theorem, and sufficient conditions for complete
coverage. See SquareSigns.prime_square_of_small_complement and
SquareSigns.prime_square_of_order.

The p-adic auxiliary lemmas below are from @ordinarybob and @Cameron-Lyons,
licensed under Apache 2.0, with individual links to the original code.
-/

/-!
Elementary estimates for complete Kloosterman sums with the inverse at zero
defined as zero. The proof squares the sum, groups by x+y and uses the
bounded fibres of z ↦ 1/z + 1/(1-z).
-/
noncomputable section
open scoped ComplexConjugate
open Finset ZMod

namespace SquareResidues

variable {p : ℕ} [Fact p.Prime]

def psi (x : ZMod p) : ℂ := stdAddChar x

@[simp] lemma psi_norm (x : ZMod p) : ‖psi x‖ = 1 :=
  AddChar.norm_apply _ _

lemma psi_add (x y : ZMod p) : psi (x + y) = psi x * psi y :=
  AddChar.map_add_eq_mul _ _ _

lemma psi_sub (x y : ZMod p) : psi (x - y) = psi x * conj (psi y) := by
  rw [sub_eq_add_neg, psi_add]
  exact congrArg (psi x * ·) (AddChar.map_neg_eq_conj stdAddChar y)

lemma sum_sq_norm {ι : Type*} (S : Finset ι) (f : ι → ZMod p) :
    ‖∑ i ∈ S, psi (f i)‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (psi (f i - f j)).re := by
  simp_rw [psi_sub]
  rw [Complex.sq_norm]
  let z := ∑ i ∈ S, psi (f i)
  have e : Complex.normSq z = (z * conj z).re := by rw [Complex.mul_conj, Complex.ofReal_re]
  rw [e]
  dsimp [z]
  rw [map_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]

lemma orthogonal (t : ZMod p) :
    ∑ b : ZMod p, (psi (b * t)).re = if t = 0 then (p : ℝ) else 0 := by
  rw [← Complex.re_sum]
  simp only [psi, AddChar.sum_mulShift t (isPrimitive_stdAddChar p), ZMod.card]
  split <;> simp

def invPair (x : ZMod p) := x⁻¹ + (1-x)⁻¹

lemma pair_ident {x y : ZMod p} (hx : x ≠ 0) (hx' : x ≠ 1)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : invPair x = invPair y) :
    x = y ∨ x = 1-y := by
  have h1 : 1-x ≠ 0 := sub_ne_zero.mpr hx'.symm
  have h2 : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  unfold invPair at h
  field_simp at h
  have : (x-y) * (x-(1-y)) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).imp sub_eq_zero.mp sub_eq_zero.mp

lemma invPair_fibre (a : ZMod p) :
    #{y : ZMod p | invPair y = a} ≤ 4 := by
  by_cases h : ∃ x : ZMod p, x ≠ 0 ∧ x ≠ 1 ∧ invPair x = a
  · obtain ⟨x,hx,hx',hxa⟩ := h
    have sub : ({y : ZMod p | invPair y = a} : Finset (ZMod p)) ⊆ ({0,1,x,1-x} : Finset (ZMod p)) := by
      intro y h
      simp only [mem_filter,mem_univ,true_and] at h
      simp only [mem_insert,mem_singleton]
      by_cases h0 : y = 0
      · exact Or.inl h0
      by_cases h1 : y = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr (pair_ident h0 h1 hx hx' (h.trans hxa.symm)))
    refine (card_le_card sub).trans ?_
    calc
      _ ≤ #({1,x,1-x} : Finset (ZMod p)) + 1 := card_insert_le _ _
      _ ≤ #({x,1-x} : Finset (ZMod p)) + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ #({1-x} : Finset (ZMod p)) + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
      _ = 4 := by simp
  · have sub : ({y : ZMod p | invPair y = a} : Finset (ZMod p)) ⊆ ({0,1} : Finset (ZMod p)) := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      by_contra! hn
      exact h ⟨y,hn.1,hn.2,(mem_filter.mp hy).2⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

def auxSum (b : ZMod p) : ℂ := ∑ x : ZMod p, psi (b * invPair x)

lemma aux_moment :
    ∑ b : ZMod p, ‖auxSum b‖ ^ 2 ≤ 4 * (p : ℝ)^2 := by
  unfold auxSum
  simp_rw [sum_sq_norm, ← mul_sub]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ZMod p, (4 : ℝ)*p := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      simp_rw [orthogonal, sub_eq_zero, @eq_comm _ (invPair x)]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast invPair_fibre (invPair x)) (by positivity)
    _ = 4 * (p : ℝ)^2 := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring

def kloosterman (a b : ZMod p) : ℂ := ∑ x : ZMod p, psi (a*x + b/x)

def lineSum (a b s : ZMod p) : ℂ :=
  ∑ x : ZMod p, psi ((a*x + b/x) + (a*(s-x) + b/(s-x)))

lemma square_by_lines (a b : ZMod p) :
    kloosterman a b ^ 2 = ∑ s : ZMod p, lineSum a b s := by
  unfold kloosterman lineSum
  rw [sq,sum_mul_sum,sum_comm (f:= fun s x : ZMod p =>
    psi ((a*x + b/x) + (a*(s-x) + b/(s-x))))]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [psi_add (a*x+b/x)]
  simpa using (Equiv.subRight x).sum_comp (fun y => psi (a*x+b/x)*psi (a*y+b/y)) |>.symm

lemma lineSum_nonzero (a b s : ZMod p) (hs : s ≠ 0) :
    lineSum a b s = psi (a*s) * auxSum (b/s) := by
  unfold lineSum auxSum
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ s hs) (fun x => psi ((a*x+b/x)+(a*(s-x)+b/(s-x)))),
    mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change psi ((a*(s*z)+b/(s*z))+(a*(s-s*z)+b/(s-s*z))) = _
  rw [← psi_add, show s-s*z=s*(1-z) by ring]
  congr 1
  simp only [invPair,div_eq_mul_inv,mul_inv_rev]
  ring

lemma kloosterman_fourth (a b : ZMod p) (hb : b ≠ 0) :
    ‖kloosterman a b‖ ^ 4 ≤ 5 * (p : ℝ)^3 := by
  have hp : 0 < p := Fact.out (p:=Nat.Prime p) |>.pos
  have lin : ∑ s : ZMod p, ‖lineSum a b s‖^2 ≤ 5 * (p : ℝ)^2 := by
    calc
      _ ≤ ∑ s : ZMod p, (‖auxSum (b/s)‖^2 + if s=0 then (p : ℝ)^2 else 0) := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : s=0
        · subst s
          simp only [if_true]
          have h0 : ‖lineSum a b 0‖ ≤ (p : ℝ) := by
            unfold lineSum
            exact (norm_sum_le _ _).trans (by simp [ZMod.card])
          exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (le_add_of_nonneg_left (sq_nonneg _))
        · rw [if_neg hs,add_zero,lineSum_nonzero _ _ _ hs,norm_mul,psi_norm,one_mul]
      _ ≤ 5 * (p : ℝ)^2 := by
        rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
        have eq : ∑ s : ZMod p, ‖auxSum (b/s)‖^2 = ∑ u : ZMod p, ‖auxSum u‖^2 :=
          Equiv.sum_comp (Equiv.divLeft₀ b hb) (fun u => ‖auxSum u‖^2)
        rw [eq]
        linarith [aux_moment (p:=p)]
  calc
    _ = ‖kloosterman a b ^ 2‖ ^ 2 := by rw [norm_pow,←pow_mul]
    _ ≤ (∑ s : ZMod p, ‖lineSum a b s‖)^2 := by
      rw [square_by_lines]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (p : ℝ) * ∑ s : ZMod p, ‖lineSum a b s‖^2 := by
      simpa [ZMod.card] using sum_mul_sq_le_sq_mul_sq univ
        (fun _ : ZMod p => (1 : ℝ)) (fun s => ‖lineSum a b s‖)
    _ ≤ (p : ℝ) * (5 * (p : ℝ)^2) := mul_le_mul_of_nonneg_left lin (by positivity)
    _ = 5 * (p : ℝ)^3 := by ring

end SquareResidues

end

noncomputable section
open Finset ZMod
namespace SquareResidues
variable {p : ℕ} [Fact p.Prime]

lemma inverse_sum_zero (a s : ZMod p) (ha : a ≠ 0) :
    ∑ y : ZMod p, psi (a / (y-s)) = 0 := by
  let e := (Equiv.subRight s).trans (Equiv.divLeft₀ a ha)
  have he : ∑ y : ZMod p, psi (a / (y-s)) = ∑ z : ZMod p, psi z :=
    Equiv.sum_comp e psi
  rw [he]
  have h := AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simpa only [psi,mul_one,if_neg one_ne_zero,Nat.cast_zero] using h

lemma mobius_identity (a b s t y : ZMod p) (hne : t ≠ s) (hs : y ≠ s) (ht : y ≠ t) :
    let z := 1 + (t-s)/(y-t)
    a/(y-s) - b/(y-t) = (a+b)/(t-s) + ((-b/(t-s))*z + (-a/(t-s))/z) := by
  dsimp only
  have hst := sub_ne_zero.mpr hne
  have hys := sub_ne_zero.mpr hs
  have hyt := sub_ne_zero.mpr ht
  rw [show (1 : ZMod p)+(t-s)/(y-t)=(y-s)/(y-t) by field_simp; ring]
  field_simp
  ring

lemma two_errors (f g : ZMod p → ℂ) (s t : ZMod p) (hf : ∀ y, ‖f y‖ = 1)
    (hg : ∀ y, ‖g y‖ = 1) (agree : ∀ y, y ≠ s → y ≠ t → f y = g y) :
    ‖∑ y, f y‖ ≤ ‖∑ y, g y‖ + 4 := by
  have small : ‖(∑ y, f y) - ∑ y, g y‖ ≤ 4 := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ y, ‖f y-g y‖ := norm_sum_le _ _
      _ ≤ ∑ y : ZMod p, ((if y=s then (2:ℝ) else 0) + if y=t then 2 else 0) := by
        refine sum_le_sum fun y _ => ?_
        have r : ‖f y - g y‖ ≤ 2 := by
          apply (norm_sub_le _ _).trans
          rw [hf,hg]
          norm_num
        by_cases e : y=s
        · rw [if_pos e]
          split <;> linarith
        by_cases e' : y=t
        · rw [if_neg e, if_pos e',zero_add]; exact r
        simp [e, e',agree _ e e']
      _ = 4 := by rw [sum_add_distrib]; simp; norm_num
  have h := norm_sub_norm_le (∑ y, f y) (∑ y, g y)
  linarith

lemma corr_bound {a b s t : ZMod p} (ha : a ≠ 0) (hne : s ≠ t ∨ a ≠ b)
    {R : ℝ} (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    ‖∑ y : ZMod p, psi (a/(y-s) - b/(y-t))‖ ≤ R + 4 := by
  by_cases same : s=t
  · subst t
    have hab := sub_ne_zero.mpr (hne.resolve_left (not_not.mpr rfl))
    simp_rw [← sub_div, inverse_sum_zero _ s hab, norm_zero]
    positivity
  let z := ((Equiv.subRight t).trans (Equiv.divLeft₀ (t-s) (sub_ne_zero.mpr (Ne.symm same)))).trans
    (Equiv.addLeft 1)
  let c := (a+b)/(t-s)
  let d := -b/(t-s)
  let e := -a/(t-s)
  let g : ZMod p → ℂ := fun y => psi (c + (d * z y + e / z y))
  have he : e ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) (sub_ne_zero.mpr (Ne.symm same))
  have hmain : ‖∑ y, g y‖ ≤ R := by
    have tr : ∑ y, g y = psi c * kloosterman d e := by
      unfold g kloosterman
      simp_rw [psi_add c]
      rw [← mul_sum]
      exact congrArg (psi c * ·) (Equiv.sum_comp z (fun x => psi (d*x+e/x)))
    rw [tr,norm_mul,psi_norm,one_mul]
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hR
      ((kloosterman_fourth _ _ he).trans hpow)
  apply le_trans (two_errors _ g s t (fun _ => psi_norm _) (fun _ => psi_norm _) ?_)
    (add_le_add_left hmain 4)
  intro y hs ht
  exact congrArg psi (mobius_identity a b s t y (Ne.symm same) hs ht)

def poleSum {ι : Type*} (S : Finset ι) (D L : ι → ZMod p) (y : ZMod p) : ℂ :=
  ∑ i ∈ S, psi (D i/(y-L i))

lemma pole_moment {ι : Type*} [DecidableEq ι] (S : Finset ι) (D L : ι → ZMod p)
    (hD : ∀ i ∈ S, D i ≠ 0)
    (hin : ∀ i ∈ S, ∀ j ∈ S, L i = L j → D i = D j → i=j)
    {R : ℝ} (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    ∑ y : ZMod p, ‖poleSum S D L y‖ ^ 2 ≤
      S.card * (p : ℝ) + (S.card : ℝ)^2 * (R+4) := by
  unfold poleSum
  simp_rw [sum_sq_norm]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S, ((p : ℝ) + S.card * (R+4)) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ S, ((if j=i then (p : ℝ) else 0)+(R+4)) := by
          refine sum_le_sum fun j hj => ?_
          rw [←Complex.re_sum]
          by_cases e : j=i
          · subst j
            have hz : psi (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _
            simp [hz,ZMod.card]
            linarith
          · rw [if_neg e,zero_add]
            refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
            apply corr_bound (hD i hi) _ hR hpow
            by_contra! hc
            exact e (hin i hi j hj hc.1 hc.2).symm
        _ = _ := by rw [sum_add_distrib,sum_ite_eq',if_pos hi,sum_const,nsmul_eq_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end SquareResidues

end

noncomputable section
open Finset ZMod Real
namespace SquareResidues
variable {p : ℕ} [Fact p.Prime]

def admissible (t : ZMod p) : Prop := 0 < t.val ∧ 2*t.val + 1 < p

lemma psi_im (t : ZMod p) :
    (psi t).im = Real.sin (2*π*(t.val:ℝ)/p) := by
  have h : stdAddChar t = Complex.exp (↑(2*π*(t.val:ℝ)/p) * Complex.I) := by
    have ht := ZMod.stdAddChar_coe (N:=p) (t.val : ℤ)
    push_cast at ht
    rw [ZMod.natCast_zmod_val] at ht
    rw [ht]
    congr 1
    push_cast
    ring
  rw [psi,h,Complex.exp_ofReal_mul_I_im]

lemma small_im (hp : 43 ≤ p) {t : ZMod p} (ht : ¬admissible t) :
    (psi t).im ≤ 1/10 := by
  rw [psi_im]
  by_cases h0 : t.val=0
  · simp [h0]
  have hp' : 43 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have h1 : (p : ℝ) ≤ 2*(t.val : ℝ) + 1 := by
    have : p ≤ 2*t.val+1 := le_of_not_gt (fun h => ht ⟨Nat.pos_of_ne_zero h0,h⟩)
    exact_mod_cast this
  have h2 : (t.val:ℝ) < p := by exact_mod_cast t.val_lt
  let θ := 2*π*(t.val:ℝ)/p
  change sin θ ≤ _
  by_cases h : π ≤ θ
  · have h' : θ-π ≤ π := by
      dsimp [θ]
      rw [sub_le_iff_le_add,div_le_iff₀ hpos]
      nlinarith [Real.pi_pos]
    have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) h'
    rw [sin_sub_pi] at hs
    linarith
  · rw [← sin_pi_sub θ]
    refine (Real.sin_le (by linarith : 0 ≤ π-θ)).trans ?_
    dsimp [θ]
    rw [sub_le_comm, le_div_iff₀ hpos]
    nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

lemma avoid_lower (hp : 43 ≤ p) {t : ZMod p} (ht : ¬admissible t) :
    3 ≤ 4*(psi (2*t)).re - 8*(psi t).im := by
  have hu := small_im hp ht
  have hl := (Complex.abs_im_le_norm (psi t))
  rw [psi_norm] at hl
  have h1 := (abs_le.mp hl).1
  have hs := Complex.sq_norm_sub_sq_re (psi t)
  rw [psi_norm] at hs
  rw [two_mul, psi_add, Complex.mul_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1)]

lemma avoid_waves {ι : Type*} (hp : 43 ≤ p) (S : Finset ι) (D L : ι → ZMod p)
    (y : ZMod p) (miss : ∀ i ∈ S, ¬ admissible (D i / (y-L i))) :
    9 * (S.card : ℝ)^2 ≤
      48 * ‖poleSum S (fun i => 2 * D i) L y‖^2 + 96 * ‖poleSum S D L y‖^2 := by
  let v := poleSum S (fun i => 2 * D i) L y
  let w := poleSum S D L y
  have h : (S.card:ℝ)*3 ≤ 4*v.re - 8*w.im := by
    have h' := sum_le_sum (s:=S) (fun i hi => avoid_lower hp (miss i hi))
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, ← mul_sum] at h'
    dsimp only [v,w,poleSum]
    rw [Complex.re_sum,Complex.im_sum]
    simpa only [mul_div_assoc] using h'
  have hv := (le_abs_self _).trans (Complex.abs_re_le_norm v)
  have hw := (neg_le_abs _).trans (Complex.abs_im_le_norm w)
  have bnd : (S.card:ℝ)*3 ≤ 4*‖v‖+8*‖w‖ := by linarith
  have sqb := pow_le_pow_left₀ (by positivity) bnd 2
  change _ ≤ 48*‖v‖^2 + 96*‖w‖^2
  nlinarith [sq_nonneg (‖v‖-‖w‖)]

/-- A collection of distinct pole-coefficient pairs with nonzero weights covers all
but O(p^(3/4)) points by inverse images of the lower half-interval. -/
lemma avoid_bound {ι : Type*} [DecidableEq ι] (hp : 43 ≤ p) (S : Finset ι)
    (hlen : p ≤ 2*S.card) (D L : ι → ZMod p)
    (hD : ∀ i ∈ S, D i ≠ 0)
    (hin : ∀ i ∈ S, ∀ j ∈ S, L i = L j → D i = D j → i=j)
    (M : Finset (ZMod p)) (miss : ∀ y ∈ M, ∀ i ∈ S, ¬ admissible (D i/(y-L i)))
    {R : ℝ} (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    (M.card : ℝ) ≤ 16 * (R+6) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hn := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa using hn
  let E := fun i => 2 * D i
  have hE : ∀ i ∈ S, E i ≠ 0 := fun i hi => mul_ne_zero h2 (hD i hi)
  have hin' : ∀ i ∈ S, ∀ j ∈ S, L i = L j → E i = E j → i=j :=
    fun i hi j hj hL hE => hin i hi j hj hL (mul_left_cancel₀ h2 hE)
  have len : (p:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast hlen
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hbase : (S.card : ℝ)*(p : ℝ) + (S.card : ℝ)^2*(R+4) ≤ (S.card : ℝ)^2*(R+6) := by
    nlinarith [mul_le_mul_of_nonneg_left len pos.le]
  have m1 := (pole_moment S D L hD hin hR hpow).trans hbase
  have m2 := (pole_moment S E L hE hin' hR hpow).trans hbase
  have total : (M.card:ℝ) * (9*(S.card:ℝ)^2) ≤ 16 * (R+6) * (9*(S.card:ℝ)^2) := by
    calc
      _ = ∑ _ ∈ M, (9*(S.card:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ M, (48*‖poleSum S E L y‖^2 + 96*‖poleSum S D L y‖^2) :=
        sum_le_sum (fun y hy => avoid_waves hp S D L y (miss y hy))
      _ ≤ ∑ y : ZMod p, (48*‖poleSum S E L y‖^2 + 96*‖poleSum S D L y‖^2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith
  exact le_of_mul_le_mul_right total (by positivity)

end SquareResidues

end

namespace A232898Aux.Carries
open Finset Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.lean#L26-L40 (via LTS Wiki)
theorem carries_bound {prime witness : ℕ} (isPrime : prime.Prime) (places : Finset ℕ)
    (carry : ∀ index ∈ places, 0 < index ∧ prime ^ index ≤ witness % prime ^ index + witness % prime ^ index) :
    places.card ≤ (Nat.centralBinom witness).factorization prime := by
  have kummer : (Nat.centralBinom witness).factorization prime =
      ((Ico 1 (Nat.log prime (witness + witness) + 1)).filter
        fun index => prime ^ index ≤ witness % prime ^ index + witness % prime ^ index).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (Nat.factorization_choose' (n := witness) (k := witness) isPrime (Nat.lt_succ_self _))
  rw [kummer]
  apply Finset.card_le_card
  intro index member
  obtain ⟨positive, enough⟩ := carry index member
  have powerBound := enough.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have indexBound := Nat.le_log_of_pow_le isPrime.one_lt powerBound
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨positive, by omega⟩, enough⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.lean#L234-L242 (via LTS Wiki)
theorem first_carry_divides {prime witness : ℕ} (isPrime : prime.Prime)
    (carry : prime ≤ 2 * (witness % prime)) : prime ∣ Nat.centralBinom witness := by
  have enough := carries_bound (places := {1}) (witness := witness) isPrime (by
    intro place member
    have one : place = 1 := Finset.mem_singleton.mp member
    subst place
    exact ⟨by decide, by simpa only [pow_one, two_mul] using carry⟩)
  simpa only [pow_one] using (isPrime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos witness).ne').mpr
    (show 1 ≤ (Nat.centralBinom witness).factorization prime by simpa using enough)

end A232898Aux.Carries

namespace A232898Aux.Digits
open Finset Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L28-L30 (via LTS Wiki)
lemma double_fac (n : ℕ) : centralBinom n * (n !) ^ 2 = (2*n)! := by
  simpa only [centralBinom, two_mul, pow_two, mul_assoc] using
    add_choose_mul_factorial_mul_factorial n n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L32-L35 (via LTS Wiki)
lemma small_unit {p a : ℕ} (hp : p.Prime) (ha : 2*a < p) :
    p.Coprime (centralBinom a) := by
  refine (hp.coprime_factorial_of_lt ha).of_dvd_right ?_
  exact ⟨(a !)^2,(double_fac a).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L37-L43 (via LTS Wiki)
lemma full_strip (p q a : ℕ) :
    (p*q+1).ascFactorial a ≡ a ! [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    rw [ascFactorial_succ, factorial_succ, show p*q+1+a=p*q+(a+1) by omega]
    exact (Nat.ModEq.modulus_mul_add (m:=p) (a:=q) (b:=a+1)).mul ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L46-L62 (via LTS Wiki)
/-- Split off all multiples of p and retain the first digit of the remaining unit. -/
lemma strip {p : ℕ} (hp : p.Prime) (q a : ℕ) :
    ∃ u : ℕ, (p*q+a)! = p^q * q ! * u ∧ u ≡ ((p-1)!)^q * a ! [MOD p] := by
  have core (n : ℕ) : ∃ u : ℕ, (p*n)! = p^n * n ! * u ∧ u ≡ ((p-1)!)^n [MOD p] := by
    induction n with
    | zero => exact ⟨1,by simp,by simp [Nat.ModEq]⟩
    | succ n ih =>
      obtain ⟨u,eq,hu⟩ := ih
      refine ⟨u*(p*n+1).ascFactorial (p-1),?_,?_⟩
      · have sp : p*(n+1)=p*n+(p-1)+1 := by rw [Nat.mul_succ]; have := hp.pos; omega
        rw [sp, factorial_succ, ← factorial_mul_ascFactorial, eq, ← sp, pow_succ,
          factorial_succ]
        ring
      · rw [pow_succ]
        exact hu.mul (full_strip _ _ _)
  obtain ⟨u,eq,hu⟩ := core q
  exact ⟨u*(p*q+1).ascFactorial a,
    by rw [← factorial_mul_ascFactorial,eq,mul_assoc],hu.mul (full_strip _ _ _)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L64-L67 (via LTS Wiki)
lemma lift_unit {p s x u v : ℕ} (dx : p^s ∣ x) (h : u ≡ v [MOD p]) :
    x*u ≡ x*v [MOD p^(s+1)] := by
  rw [pow_succ]
  exact (h.mul_left' x).of_dvd (Nat.mul_dvd_mul dx (dvd_refl _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L69-L77 (via LTS Wiki)
lemma move_unit {p s x y u v a b : ℕ} (eq : x*u = y*v)
    (hu : u ≡ a [MOD p]) (hv : v ≡ b [MOD p]) (cop : p.Coprime a) (div : p^s ∣ y) :
    x*a ≡ y*b [MOD p^(s+1)] := by
  have cop' : p.Coprime u := by
    rw [Coprime, Nat.gcd_comm,hu.gcd_eq,Nat.gcd_comm]
    exact cop
  have dx : p^s ∣ x :=
    (cop'.pow_left s).dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_of_dvd_left div _)
  exact (lift_unit dx hu).symm.trans (by rw [eq];exact lift_unit div hv)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L79-L97 (via LTS Wiki)
lemma low_digit {p q a s : ℕ} (hp : p.Prime) (small : 2*a < p)
    (dv : p^s ∣ centralBinom q) :
    centralBinom (p*q+a) ≡ centralBinom q * centralBinom a [MOD p^(s+1)] := by
  obtain ⟨u,eu,hu⟩ := strip hp q a
  obtain ⟨v,ev,hv⟩ := strip hp (2*q) (2*a)
  have eq : centralBinom (p*q+a) * u^2 = centralBinom q * v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (p^q * q !)^2 by
      have := hp.pos; positivity)
    calc
      _ = centralBinom (p*q+a) * ((p*q+a)!)^2 := by rw [eu]; ring
      _ = (p*(2*q)+2*a)! := by rw [double_fac]; ring_nf
      _ = _ := by rw [ev,← double_fac, mul_comm 2 q,pow_mul]; ring
  have cop := ((hp.coprime_factorial_of_lt (show p-1 < p by have := hp.pos;omega)).pow_right q
    |>.mul_right (hp.coprime_factorial_of_lt (show a < p by omega))).pow_right 2
  have h := move_unit eq (hu.pow 2) hv cop dv
  apply Nat.ModEq.cancel_right_of_coprime (cop.pow_left (s+1))
  convert h using 1
  rw [← double_fac, mul_comm 2 q,pow_mul]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L100-L121 (via LTS Wiki)
/-- Consecutive products of complementary factorials differ by a sign. -/
lemma reverse_fact {p j : ℕ} (hj : j < p) :
    (↑((p-1-j)!) : ℤ) * ↑(j !) ≡ (-1 : ℤ)^j * ↑((p-1)!) [ZMOD p] := by
  induction j with
  | zero => simp [Int.ModEq]
  | succ j ih =>
    have e := ih (by omega)
    let a := p-1-(j+1)
    have ea : p-1-j = a+1 := by unfold a; omega
    rw [ea,factorial_succ,Nat.cast_mul] at e
    rw [pow_succ, factorial_succ,Nat.cast_mul]
    calc
      _ ≡ -1 * (↑(a+1 : ℕ) * ↑(a !) * ↑(j !)) [ZMOD p] := by
        apply Int.modEq_of_dvd
        refine ⟨-↑(a !) * ↑(j !),?_⟩
        rw [show p - 1 - j.succ = a by rfl]
        push_cast
        have ex : (p : ℤ) = ↑a + ↑j + 2 := by unfold a;omega
        -- Only replace the factor outside the factorial.
        conv_rhs => lhs; rw [ex]
        ring
      _ ≡ -1 * ((-1 : ℤ)^j * ↑((p-1)!)) [ZMOD p] := e.mul_left _
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L123-L140 (via LTS Wiki)
lemma reflect_digit {p j : ℕ} (hp : p.Prime) (hj : 2*j < p) :
    centralBinom j * ((p-1)!) * ((p-1-2*j)!) ≡ ((p-1-j)!)^2 [MOD p] := by
  apply Nat.ModEq.cancel_right_of_coprime
    ((hp.coprime_factorial_of_lt (show j < p by omega)).pow_right 2)
  have double : (p-1-2*j)! * (2*j)! ≡ (p-1)! [MOD p] := by
    have h := reverse_fact hj
    rw [pow_mul,neg_one_sq,one_pow,one_mul] at h
    exact_mod_cast h
  have one : ((p-1-j)! * j !)^2 ≡ ((p-1)!)^2 [MOD p] := by
    have h := (reverse_fact (show j < p by omega)).pow 2
    rw [mul_pow ((-1 : ℤ)^j), ← pow_mul, mul_comm j, pow_mul, neg_one_sq,one_pow,one_mul] at h
    exact_mod_cast h
  calc
    _ = (p-1)! * ((p-1-2*j)! * (2*j)!) := by rw [← double_fac];ring
    _ ≡ (p-1)! * (p-1)! [MOD p] := double.mul_left _
    _ = ((p-1)!)^2 := by ring
    _ ≡ ((p-1-j)! * j !)^2 [MOD p] := one.symm
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L142-L143 (via LTS Wiki)
lemma odd_fac (n : ℕ) : (2*n+1)*centralBinom n*(n !)^2 = (2*n+1)! := by
  rw [mul_assoc,double_fac,factorial_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L146-L180 (via LTS Wiki)
/-- In a continuing carry, a digit complementary to j cancels the factor C(2j,j). -/
lemma high_digit {p q j s : ℕ} (hp : p.Prime) (small : 2*j < p)
    (dv : p^s ∣ (2*q+1)*centralBinom q) :
    let n := p*q+(p-1-j)
    centralBinom j*((2*n+1)*centralBinom n) ≡ p*((2*q+1)*centralBinom q) [MOD p^(s+2)] := by
  let n := p*q+(p-1-j)
  dsimp only
  obtain ⟨u,eu,hu⟩ := strip hp q (p-1-j)
  obtain ⟨v,ev,hv⟩ := strip hp (2*q+1) (p-1-2*j)
  have eq : (centralBinom j*((2*n+1)*centralBinom n)) * u^2 =
      p*((2*q+1)*centralBinom q) * (centralBinom j*v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (p^q * q !)^2 by
      have := hp.pos; positivity)
    calc
      _ = centralBinom j * ((2*n+1)*centralBinom n*(n !)^2) := by
        rw [show n ! = _ from eu];ring
      _ = centralBinom j * (p*(2*q+1)+(p-1-2*j))! := by
        rw [odd_fac,show 2*n+1=p*(2*q+1)+(p-1-2*j) by
          unfold n
          rw [mul_add p, mul_one, ← mul_assoc p, mul_comm p 2, mul_assoc]
          omega]
      _ = _ := by
        rw [ev,← odd_fac,pow_succ, mul_comm 2 q,pow_mul];ring
  have cop := ((hp.coprime_factorial_of_lt (show p-1 < p by omega)).pow_right q
    |>.mul_right (hp.coprime_factorial_of_lt (show p-1-j < p by omega))).pow_right 2
  have dv' : p^(s+1) ∣ p*((2*q+1)*centralBinom q) := by
    rw [pow_succ, mul_comm];exact Nat.mul_dvd_mul_left p dv
  have hv' : centralBinom j * v ≡ (((p-1)!)^q * (p-1-j)!)^2 [MOD p] := by
    calc
      _ ≡ centralBinom j * (((p-1)!)^(2*q+1) * (p-1-2*j)!) [MOD p] := hv.mul_left _
      _ = (((p-1)!)^q)^2 * (centralBinom j * ((p-1)!) * ((p-1-2*j)!)) := by
        rw [pow_succ,mul_comm 2 q,pow_mul];ring
      _ ≡ (((p-1)!)^q)^2 * ((p-1-j)!)^2 [MOD p] := (reflect_digit hp small).mul_left _
      _ = _ := by ring
  exact Nat.ModEq.cancel_right_of_coprime (cop.pow_left (s+2))
    (move_unit eq (hu.pow 2) hv' cop dv')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L182-L183 (via LTS Wiki)
lemma below_power {p s x y : ℕ} (h : x ≡ y [MOD p^(s+1)]) (d : p^s ∣ y) :
    p^s ∣ x := (h.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).2 d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L185-L186 (via LTS Wiki)
lemma times_p {p s x : ℕ} (d : p^s ∣ x) : p^(s+1) ∣ p*x := by
  rw [pow_succ,mul_comm]; exact Nat.mul_dvd_mul_left _ d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L189-L217 (via LTS Wiki)
/-- At the beginning of a run of carries, the sign changes. -/
lemma begin_run {p q j s : ℕ} (hp : p.Prime) (small : 2*j+1 < p)
    (dv : p^s ∣ (2*q+1)*centralBinom q) :
    let n := p*q+(p-1-j)
    (2*j+1)*centralBinom j * centralBinom n + p*((2*q+1)*centralBinom q)
      ≡ 0 [MOD p^(s+2)] := by
  intro n
  have sum : p ∣ (2*j+1)+(2*n+1) := by
    refine ⟨2*(q+1),?_⟩
    dsimp only [n]
    rw [← mul_assoc p, mul_comm p 2, mul_assoc, Nat.mul_succ]
    omega
  have cop : p.Coprime (2*n+1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hn
    exact Nat.not_dvd_of_pos_of_lt (by omega) small ((Nat.dvd_add_iff_left hn).mpr sum)
  have hc := high_digit (j:=j) hp (by omega) dv
  apply Nat.ModEq.cancel_left_of_coprime (cop.pow_left (s+2))
  rw [mul_zero]
  calc
    _ = (2*j+1) * (centralBinom j*((2*n+1)*centralBinom n)) +
        (2*n+1) * (p*((2*q+1)*centralBinom q)) := by ring
    _ ≡ (2*j+1) * (p*((2*q+1)*centralBinom q)) +
        (2*n+1) * (p*((2*q+1)*centralBinom q)) [MOD p^(s+2)] :=
      (hc.mul_left _).add_right _
    _ = (p*((2*q+1)*centralBinom q)) * ((2*j+1)+(2*n+1)) := by ring
    _ ≡ 0 [MOD p^(s+2)] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [pow_succ p (s+1)]
      exact Nat.mul_dvd_mul (times_p dv) sum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean#L511-L512 (via LTS Wiki)
lemma fast_binom (n : ℕ) : centralBinom n = (2*n)! / (n !)^2 := by
  exact Nat.eq_div_of_mul_eq_left (by have := factorial_pos n; positivity) (double_fac n)

end A232898Aux.Digits

/-!
# A232898. A third-digit carry for prime-square moduli.

The supporting p-adic digit lemmas are from @Cameron-Lyons' reduction
oeis-a232898.R1.H1.R1.H2.R1 and @ordinarybob's reduction
oeis-a232898.R1.H1.R1. Here the carry starts in digit 3 of the witness,
counting from the units digit. This leaves both low digits carry-free.
-/
noncomputable section

open Finset ZMod Nat
open A232898Aux.Carries
open A232898Aux.Digits

namespace SquareResidues

def Hit (p x y : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ (centralBinom k+k) % (p^2) = x+p*y

def U (j : ℕ) := (2*j+1)*centralBinom j

lemma U_step (j : ℕ) : (j+1)*U (j+1) = (4*(j+1)+2)*U j := by
  unfold U
  rw [mul_left_comm, succ_mul_centralBinom_succ]
  ring

lemma small_two_digits {p x y : ℕ} (hx : x < p) (hy : y < p) : x+p*y < p^2 := by
  have h := Nat.mul_le_mul_left p (show y+1 ≤ p by omega)
  rw [Nat.mul_succ,←pow_two] at h
  omega

lemma prepend_small {p b x : ℕ} (hx : 2*x < p) (hb : 2*b + 1 ≤ p^2) :
    2*(p*b+x)+1 ≤ p*p^2 := by
  have h := Nat.mul_le_mul_left p hb
  rw [mul_add,mul_one,mul_left_comm p 2] at h
  omega

lemma square_length {p b d x : ℕ} (hx : 2*x < p) (hd : 2*d < p) (hb : 2*b+1 ≤ p^2) :
    2*(p*(p*b+d)+x) ≤ (p^2)^2+6 := by
  have h := Nat.mul_le_mul_left p (prepend_small hd hb)
  rw [mul_add,mul_one,mul_left_comm p 2,←mul_assoc p p, ←pow_two,←pow_two] at h
  omega

lemma U_unit {p j : ℕ} (hp : p.Prime) (hj : 2*j+1 < p) : p.Coprime (U j) := by
  unfold U
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hj)).mul_right
    (small_unit hp (by omega))

/-- The ratio U(b)/U(j) enters the second digit through the upper two
digits b and p−1−j. Both b and j may be chosen independently. -/
lemma ratio_hit {p x y d b j : ℕ} (hp : p.Prime) (hx : 2*x < p) (hy : y < p)
    (hd : 2*d < p) (hb : 2*b+1 < p) (hj : 2*j+1 < p)
    (matchDigit : U j * d ≡ U j * y + U b * (centralBinom d * centralBinom x) [MOD p]) :
    Hit p x y := by
  let B := p*b + (p-1-j)
  let k := p*(p*B+d)+x
  have hB : 2*B + 1 ≤ p^2 := by
    have h := Nat.mul_le_mul_left p (show 2*b+2 ≤ p by omega)
    rw [mul_add,mul_left_comm p 2,←pow_two] at h
    dsimp [B]
    omega
  have hpos : 0 < B := by dsimp [B];omega
  have dv : p ∣ centralBinom B := by
    apply first_carry_divides hp
    dsimp [B]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : p-1-j < p)]
    omega
  have key : U j * centralBinom B + p * U b ≡ 0 [MOD p^2] :=
    begin_run (s:=0) (q:=b) hp hj (by simp)
  have pull : centralBinom k ≡ centralBinom B * (centralBinom d * centralBinom x) [MOD p^2] := by
    have a := low_digit (s:=1) hp hd (by simpa using dv : p^1 ∣ centralBinom B)
    have d' : p^1 ∣ centralBinom (p*B+d) :=
      below_power a (dvd_mul_of_dvd_left (by simpa using dv) _)
    rw [←mul_assoc]
    exact (low_digit hp hx d').trans (a.mul_right _)
  have aligned : k ≡ x + p*d [MOD p^2] := by
    rw [show k=p^2*B+(x+p*d) by dsimp [k]; ring]
    exact Nat.ModEq.modulus_mul_add
  have lifted : p * (U j * d) ≡ p * (U j * y + U b * (centralBinom d * centralBinom x)) [MOD p^2] := by
    rw [pow_two]
    exact matchDigit.mul_left' p
  have ht : centralBinom k+k ≡ x+p*y [MOD p^2] := by
    apply Nat.ModEq.cancel_left_of_coprime ((U_unit hp hj).pow_left 2)
    calc
      _ ≡ U j * (centralBinom B * (centralBinom d*centralBinom x) + (x+p*d)) [MOD p^2] :=
        (pull.add aligned).mul_left _
      _ = U j * (centralBinom B * (centralBinom d*centralBinom x) + x) + p * (U j * d) := by ring
      _ ≡ U j * (centralBinom B * (centralBinom d*centralBinom x) + x) +
          p * (U j * y + U b * (centralBinom d*centralBinom x)) [MOD p^2] :=
        lifted.add_left _
      _ = (U j * centralBinom B + p * U b) * (centralBinom d * centralBinom x) + U j * (x+p*y) := by ring
      _ ≡ U j * (x+p*y) [MOD p^2] := by
        simpa only [zero_mul,zero_add] using
          (key.mul_right (centralBinom d * centralBinom x)).add_right (U j * (x+p*y))
  have pp := hp.pos
  exact ⟨k,by change 0 < k; unfold k; positivity,square_length hx hd hB,
    Eq.trans ht (Nat.mod_eq_of_lt (small_two_digits (by omega) hy))⟩

variable {p : ℕ} [Fact p.Prime]

def A (p x d : ℕ) : ZMod p := ↑(centralBinom d * centralBinom x)
def pole (p x d : ℕ) : ZMod p := (d : ZMod p) - 4*A p x d
def weight (p x d : ℕ) : ZMod p := -2*A p x d

lemma weight_nonzero {x d : ℕ} (hp : 43 ≤ p) (hx : 2*x < p) (hd : 2*d < p) :
    weight p x d ≠ 0 := by
  have prime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hn := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa using hn
  apply mul_ne_zero (neg_ne_zero.mpr h2)
  rw [A,ne_eq,ZMod.natCast_eq_zero_iff]
  exact prime.coprime_iff_not_dvd.mp ((small_unit prime hd).mul_right (small_unit prime hx))

lemma adjacent_hit {x d : ℕ} {y : ZMod p} (hx : 2*x < p) (hd : 2*d < p)
    (good : admissible (weight p x d / (y-pole p x d))) :
    Hit p x y.val := by
  let t := weight p x d / (y-pole p x d)
  have ht : 0 < t.val ∧ 2*t.val+1 < p := good
  have tne : t ≠ 0 := fun e => by rw [e] at ht; simp at ht
  have den : y-pole p x d ≠ 0 := by
    intro e
    exact tne (by dsimp [t];rw [e,div_zero])
  have base : t*((d:ZMod p)-y) = (4*t+2)*A p x d := by
    have eq : t * (y-pole p x d) = weight p x d := div_mul_cancel₀ _ den
    unfold pole weight at eq
    linear_combination -eq
  let j := t.val-1
  have jt : j+1=t.val := by dsimp [j];omega
  have hnat : (↑(j+1 : ℕ) : ZMod p) = t := by rw [jt,ZMod.natCast_zmod_val]
  have hU : t * (↑(U (j+1)) : ZMod p) = (4*t+2) * (↑(U j) : ZMod p) := by
    rw [←hnat]
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) (U_step j)
    push_cast at hh ⊢
    exact hh
  have digit : U j * d ≡ U j * y.val + U (j+1) * (centralBinom d * centralBinom x) [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val]
    apply mul_left_cancel₀ tne
    unfold A at base
    rw [Nat.cast_mul] at base
    linear_combination (↑(U j) : ZMod p)*base - ((centralBinom d : ZMod p)*centralBinom x)*hU
  exact ratio_hit Fact.out hx y.val_lt hd (by omega) (by omega) digit

lemma high_hit {x : ℕ} (hx : x < p) (high : p ≤ 2*x) (y : ZMod p) :
    Hit p x y.val := by
  have prime : p.Prime := Fact.out
  have pos := prime.pos
  let r := x + p*y.val
  have hr : r < p^2 := small_two_digits hx y.val_lt
  let k := p^2*(p-1) + r
  have hlarge : 2 ≤ p := prime.two_le
  have decomp : k + p^2 = p^3 + r := by
    rw [show k+p^2 = p^2*(p-1+1)+r by dsimp [k]; ring, Nat.sub_add_cancel (by omega), pow_succ p 2]
  have bound : k < p^3 := by omega
  have p2 : 2*p^2 ≤ p^3 := by
    rw [show p^3=p*p^2 by ring]
    exact Nat.mul_le_mul_right _ hlarge
  have low : k % p = x := by
    rw [show k=p*(p*(p-1)+y.val)+x by dsimp [k,r];ring,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hx]
  have dv : p^2 ∣ centralBinom k := by
    apply (prime.pow_dvd_iff_le_factorization (centralBinom_pos k).ne').mpr
    have bound2 := carries_bound (witness:=k) prime {1,3} (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · rw [pow_one,low];omega
      · rw [Nat.mod_eq_of_lt bound];omega)
    exact (show 2 ≤ #({1,3} : Finset ℕ) by decide).trans bound2
  have short : 2*k ≤ (p^2)^2+6 := by
    have full : p*p^3=(p^2)^2 := by ring
    have a := Nat.mul_le_mul_right k hlarge
    have b := Nat.mul_lt_mul_of_pos_left bound pos
    omega
  have p3 := pow_pos pos 3
  refine ⟨k,by omega,short,?_⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod]
  dsimp only [k]
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

open scoped Classical in
def missing (p x : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter (fun y : ZMod p => ¬ Hit p x y.val)

lemma missing_of_low {x : ℕ} (hp : 43 ≤ p) (hx : 2*x < p) {R : ℝ}
    (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    ((missing p x).card : ℝ) ≤ 16 * (R+6) := by
  classical
  let S := Finset.range ((p+1)/2)
  have len : p ≤ 2 * S.card := by dsimp [S]; rw [card_range];omega
  have hsmall : ∀ d ∈ S, 2*d < p := fun d h => by
    have := mem_range.mp h
    omega
  apply avoid_bound hp S len (weight p x) (pole p x)
    (fun i hi => weight_nonzero hp hx (hsmall i hi)) _ _ _ hR hpow
  · intro i hi j hj hL hD
    unfold weight at hD
    unfold pole at hL
    have eq : (i : ZMod p) = j := by linear_combination hL - 2*hD
    have vals := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by have := hsmall i hi;omega : i < p),
        ZMod.val_natCast_of_lt (by have := hsmall j hj;omega : j < p)] at vals
    exact vals
  · intro y hy d hd good
    exact (mem_filter.mp hy).2 (adjacent_hit hx (hsmall d hd) good)

/-- Uniform bound for each fixed units digit. All but O(p^(3/4)) choices
of the second digit are reached in Sun's original interval. -/
theorem prime_square_row {x : ℕ} (hx : x < p) {R : ℝ}
    (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    ((missing p x).card : ℝ) ≤ 16 * (R+6) := by
  classical
  by_cases hp : 43 ≤ p
  · by_cases hlow : 2*x < p
    · exact missing_of_low hp hlow hR hpow
    have emp : missing p x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      exact (mem_filter.mp hy).2 (high_hit hx (by omega) y)
    rw [emp,card_empty,Nat.cast_zero]
    positivity
  · have hc : (missing p x).card ≤ p := by simpa [ZMod.card] using card_le_univ (missing p x)
    have hb : ((missing p x).card : ℝ) < 43 := by exact_mod_cast (by omega : (missing p x).card < 43)
    linarith

end SquareResidues

end

/-!
The omitted residues use the exact range from A232898, part (i), first claim.
The theorem estimates their number and does not assume that the range is complete.
-/
noncomputable section
open Finset ZMod Nat Real Filter

namespace SquareResidues

open scoped Classical in
def omitted (n : ℕ) := (Finset.range n).filter fun r =>
  ¬ ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2 + 6 ∧ (centralBinom k+k)%n=r

lemma omitted_le (n : ℕ) : (omitted n).card ≤ n := by
  classical
  unfold omitted
  exact (card_filter_le _ _).trans (by rw [card_range])

lemma omitted_rows {p : ℕ} [Fact p.Prime] :
    (omitted (p^2)).card ≤ ∑ x ∈ Finset.range ((p+1)/2), (missing p x).card := by
  classical
  let row (x : ℕ) := (missing p x).image (fun y : ZMod p => x+p*y.val)
  let I := Finset.range ((p+1)/2)
  have sub : omitted (p^2) ⊆ I.biUnion row := by
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
    have hr3 := mem_range.mp hr1
    have hp : 0 < p := (Fact.out : p.Prime).pos
    let x := r%p
    let y := (↑(r/p) : ZMod p)
    have xl : x < p := Nat.mod_lt r hp
    have yl : r/p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_two]; exact hr3)
    have decomp : x+p*y.val = r := by
      unfold y x
      rw [ZMod.val_natCast_of_lt yl,Nat.mod_add_div]
    have nohit : ¬ Hit p x y.val := by
      unfold Hit
      rw [decomp]
      exact hr2
    have hlow : 2*x < p := by
      by_contra! bad
      exact nohit (high_hit xl bad y)
    refine mem_biUnion.mpr ⟨x,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,nohit⟩, decomp⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

lemma omitted_explicit {p : ℕ} (hp : p.Prime) {R : ℝ}
    (hR : 0 ≤ R) (hpow : 5*(p : ℝ)^3 ≤ R^4) :
    ((omitted (p^2)).card : ℝ) ≤ (((p+1)/2 : ℕ):ℝ) * (16 * (R+6)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  calc
    _ ≤ ∑ x ∈ Finset.range ((p+1)/2), ((missing p x).card:ℝ) := by
      exact_mod_cast (omitted_rows (p:=p))
    _ ≤ ∑ _ ∈ Finset.range ((p+1)/2), (16 * (R+6)) := by
      refine sum_le_sum fun x hx => prime_square_row (by have := mem_range.mp hx; omega) hR hpow
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

/-- In every prime-square modulus, the fourth power of the number of missing
residues is at most 21000 p^7. In particular their proportion tends to zero. -/
theorem prime_square_bound {p : ℕ} (hp : p.Prime) :
    (omitted (p^2)).card ^ 4 ≤ 21000 * p ^ 7 := by
  by_cases hsm : p ≤ 21000
  · calc
      _ ≤ (p^2)^4 := Nat.pow_le_pow_left (omitted_le (p^2)) 4
      _ = p*p^7 := by ring
      _ ≤ 21000 * p^7 := Nat.mul_le_mul_right (p^7) hsm
  let R := √(√(5*(p:ℝ)^3))
  have hR : 0 ≤ R := by unfold R; positivity
  have hp' : 21000 ≤ (p:ℝ) := by exact_mod_cast (show 21000 ≤ p by omega)
  have hpow : R^4 = 5*(p:ℝ)^3 := by
    rw [show R^4=(R^2)^2 by ring]
    unfold R
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hl : 2000 ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hR
    rw [hpow]
    have he := pow_le_pow_left₀ (by norm_num) hp' 3
    linarith
  let N := ((p+1)/2:ℕ)
  have hn : 2*(N:ℝ) ≤ p + 1 := by
    exact_mod_cast (show 2*N ≤ p+1 by unfold N;omega)
  have hb : ((omitted (p^2)).card:ℝ) ≤ (161/20:ℝ)*p*R := by
    refine (omitted_explicit hp hR hpow.ge).trans ?_
    change (N:ℝ) * (16*(R+6)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ R+6 by positivity),
      mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hl)]
  have main : ((omitted (p^2)).card:ℝ)^4 ≤ 21000 * (p:ℝ)^7 := by
    calc
      _ ≤ ((161/20:ℝ)*p*R)^4 := pow_le_pow_left₀ (by positivity) hb 4
      _ = ((161/20:ℝ)^4*5) * (p:ℝ)^7 := by rw [mul_pow,hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact_mod_cast main

/-- The exceptional proportion vanishes along the primes. -/
theorem prime_square_density :
    Tendsto (fun p : ℕ => ((omitted (p^2)).card : ℝ)/(p:ℝ)^2)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (21000 / ε^4)
  filter_upwards [mem_inf_of_left (eventually_ge_atTop N),
    mem_inf_of_right (mem_principal_self {p : ℕ | p.Prime})] with p hlarge hp
  change p.Prime at hp
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs : 21000 / ε^4 < p := hN.trans_le (by exact_mod_cast hlarge)
  have ht := (div_lt_iff₀ (by positivity : 0 < ε^4)).mp hs
  have hc : ((omitted (p^2)).card:ℝ)^4 ≤ 21000 * (p:ℝ)^7 := by
    exact_mod_cast prime_square_bound hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  apply hc.trans_lt
  convert mul_lt_mul_of_pos_right ht (pow_pos pos 7) using 1
  ring

end SquareResidues

end

/-!
# A quadratic character cannot alternate in this pattern

We use a doubled coordinate on the half-block. Two distinct even roots
of a monic quadratic would force the character to be positive on every
other even index and negative on every odd index. Doubling the argument
gives an incompatible identity.
-/
open Finset ZMod
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

lemma nz_cast {n : ℕ} (hn : 0<n) (lt : n<p) : (n:ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hn lt)

lemma cast_neq {m n : ℕ} (hm : m<p) (hn : n<p) (hne : m≠n) : (m:ZMod p) ≠ n := by
  intro h
  have eq := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hm,ZMod.val_natCast_of_lt hn] at eq
  exact hne eq

lemma quad_sum {a b : ZMod p} (hp : 43 ≤ p) (hne : a ≠ b) :
    ∑ v : ZMod p, quadraticChar (ZMod p) ((v-a)*(v-b)) = -1 := by
  let e := ((Equiv.subRight b).trans (Equiv.divLeft₀ (b-a) (sub_ne_zero.mpr hne.symm))).trans
    (Equiv.addLeft 1)
  have hz : ∑ v : ZMod p, quadraticChar (ZMod p) (e v) = 0 := by
    rw [Equiv.sum_comp]
    exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n];omega)
  have hid (v : ZMod p) :
      quadraticChar (ZMod p) (e v) =
        quadraticChar (ZMod p) ((v-a)*(v-b)) + if v=b then 1 else 0 := by
    change quadraticChar (ZMod p) (1 + (b-a)/(v-b)) = _
    by_cases hv : v=b
    · subst v; simp
    rw [if_neg hv,add_zero]
    have h1 := sub_ne_zero.mpr hv
    rw [show (v-a)*(v-b)=(1+(b-a)/(v-b))*(v-b)^2 by field_simp;ring]
    rw [map_mul,quadraticChar_sq_one' h1,mul_one]
  simp_rw [hid] at hz
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at hz
  linarith

lemma parity_sum (hp : 43 ≤ p) :
    ∑ v : ZMod p, (if v.val % 2 = 0 then (1:ℤ) else -1) = 1 := by
  let f := fun v : ZMod p => if v.val % 2 = 0 then (1:ℤ) else -1
  have odd : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hid (v : ZMod p) : f v + f (-v) = if v=0 then 2 else 0 := by
    by_cases e : v=0
    · subst v; norm_num [f]
    dsimp [f]
    rw [if_neg e,ZMod.neg_val, if_neg e]
    have := v.val_lt
    split_ifs <;> omega
  have h := sum_congr (s₁:=(univ : Finset (ZMod p))) rfl (fun v _ => hid v)
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)] at h
  have hneg : ∑ v : ZMod p, f (-v) = ∑ v, f v := Equiv.sum_comp (Equiv.neg _) f
  rw [hneg] at h
  change ∑ v, f v = 1
  omega

lemma forced_parity {A B : ℕ} (hp : 43 ≤ p) (ha : A < p) (hb : B < p) (hne : A ≠ B)
    (ae : A%2=0) (be : B%2=0)
    (hall : ∀ v : ZMod p, v.val%2=0 → v≠A → v≠B →
      quadraticChar (ZMod p) ((v-A)*((v:ZMod p)-B)) = 1)
    (n : ℕ) (hn : n<p) (nA : n≠A) (nB : n≠B) :
    quadraticChar (ZMod p) (((n:ZMod p)-A)*((n:ZMod p)-B)) = if n%2=0 then 1 else -1 := by
  let f := fun v : ZMod p => if v.val%2=0 then (1:ℤ) else -1
  let g := fun v : ZMod p => f v - (if v=A then 1 else 0) - (if v=B then 1 else 0)
  let q := fun v : ZMod p => quadraticChar (ZMod p) ((v-A)*((v:ZMod p)-B))
  have ne := cast_neq ha hb hne
  have le (v : ZMod p) (_ : v ∈ univ) : g v ≤ q v := by
    dsimp only [g,f,q]
    by_cases hv : v=A
    · subst v; simp [ZMod.val_natCast_of_lt ha,ae,ne]
    by_cases hw : v=B
    · subst v; simp [ZMod.val_natCast_of_lt hb,be,ne.symm]
    rw [if_neg hv, if_neg hw,sub_zero,sub_zero]
    split
    · exact (hall v (by assumption) hv hw).ge
    · rcases quadraticChar_dichotomy (mul_ne_zero (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hw)) with h|h <;> omega
  have sums : ∑ v, g v = ∑ v, q v := by
    unfold g q
    rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _), quad_sum hp ne]
    change (∑ v, f v) - 1 - 1 = -1
    rw [show ∑ v, f v = 1 from parity_sum hp]; norm_num
  have eq := (sum_eq_sum_iff_of_le le).mp sums (n:ZMod p) (mem_univ _)
  dsimp only [g,f,q] at eq
  rw [if_neg (cast_neq hn ha nA),if_neg (cast_neq hn hb nB),ZMod.val_natCast_of_lt hn,
    sub_zero,sub_zero] at eq
  exact eq.symm

lemma double_q {A B v : ZMod p} (ne : 2*(2*v-A-B) ≠ 0) :
    quadraticChar (ZMod p) (((2*v-A)-A)*((2*v-A)-B)) *
    quadraticChar (ZMod p) (((2*v-B)-A)*((2*v-B)-B)) =
    quadraticChar (ZMod p) ((v-A)*((v:ZMod p)-B)) := by
  rw [←map_mul,show ((2*v-A-A)*(2*v-A-B))*((2*v-B-A)*(2*v-B-B))=
      (2*(2*v-A-B))^2 * ((v-A)*((v:ZMod p)-B)) by ring]
  rw [map_mul,quadraticChar_sq_one' ne,one_mul]

lemma quad_parity_contradiction {A B : ℕ} (hp : 43 ≤ p)
    (sum : A+B+1=p) (sm : A<B) (ae : A%2=0) (be : B%2=0)
    (hall : ∀ v : ZMod p, v.val%2=0 → v≠A → v≠B →
      quadraticChar (ZMod p) ((v-A)*((v:ZMod p)-B)) = 1) : False := by
  have q := forced_parity hp (by omega : A<p) (by omega : B<p) (by omega : A≠B) ae be hall
  have cast_sum : (A:ZMod p)+B+1=0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) sum
    push_cast at h
    simpa using h
  have corr (v a b : ℕ) (h : 2*v+1<p) (va : (a:ZMod p)+A=2*(v:ZMod p))
      (vb : (b:ZMod p)+B=2*(v:ZMod p)) :
      quadraticChar (ZMod p) (((a:ZMod p)-A)*((a:ZMod p)-B)) *
      quadraticChar (ZMod p) (((b:ZMod p)-A)*((b:ZMod p)-B)) =
      quadraticChar (ZMod p) (((v:ZMod p)-A)*((v:ZMod p)-B)) := by
    have h2 : (2 : ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
    have hn : 2*((v:ZMod p))-A-B ≠ 0 := by
      rw [show 2*(v:ZMod p)-A-B=↑(2*v+1:ℕ) by push_cast;linear_combination -cast_sum]
      exact nz_cast (by omega) h
    rw [show (a:ZMod p)=2*(v:ZMod p)-A by linear_combination va,
      show (b:ZMod p)=2*(v:ZMod p)-B by linear_combination vb]
    exact double_q (mul_ne_zero h2 hn)
  have add (c n : ℕ) (hc : c≤p+n) : ((↑(p+n-c:ℕ) : ZMod p)+c)=n := by
    rw [← Nat.cast_add,Nat.sub_add_cancel hc,Nat.cast_add,ZMod.natCast_self,zero_add]
  by_cases hs : A≤2
  · have u : (↑(8-A:ℕ) : ZMod p)+A=2*(↑(4:ℕ) : ZMod p) := by
      rw [←Nat.cast_add,Nat.sub_add_cancel (by omega)];norm_num
    have v : (↑(p+8-B:ℕ) : ZMod p)+B=2*(↑(4:ℕ) : ZMod p) := by
      rw [add B 8 (by omega)];norm_num
    have h := corr 4 (8-A) (p+8-B) (by omega) u v
    rw [q (8-A) (by omega) (by omega) (by omega),
      q (p+8-B) (by omega) (by omega) (by omega), q 4 (by omega) (by omega) (by omega)] at h
    split_ifs at h <;> omega
  · have u : (↑(p+2-A:ℕ) : ZMod p)+A=2*(↑(1:ℕ) : ZMod p) := by
      rw [add A 2 (by omega)];norm_num
    have v : (↑(p+2-B:ℕ) : ZMod p)+B=2*(↑(1:ℕ) : ZMod p) := by
      rw [add B 2 (by omega)];norm_num
    have h := corr 1 (p+2-A) (p+2-B) (by omega) u v
    rw [q (p+2-A) (by omega) (by omega) (by omega),
      q (p+2-B) (by omega) (by omega) (by omega), q 1 (by omega) (by omega) (by omega)] at h
    split_ifs at h <;> omega

end SquareSigns

open Nat Finset ZMod
open A232898Aux.Digits
namespace SquareSigns

variable {p : ℕ} [Fact p.Prime]

lemma central_unit {i : ℕ} (hi : 2*i < p) : (centralBinom i : ZMod p) ≠ 0 := by
  have prime : p.Prime := Fact.out
  exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (prime.coprime_iff_not_dvd.mp (small_unit prime hi))

lemma char_central {i : ℕ} (hi : 2*i < p) :
    quadraticChar (ZMod p) (centralBinom i) = quadraticChar (ZMod p) ((2*i)!) := by
  have prime : p.Prime := Fact.out
  have ne : (i ! : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (prime.coprime_iff_not_dvd.mp (prime.coprime_factorial_of_lt (by omega)))
  rw [← double_fac,Nat.cast_mul, Nat.cast_pow, map_mul,quadraticChar_sq_one' ne,mul_one]

lemma char_reflection {h i : ℕ} (hh : 2*h+1=p) (hi : i≤h) :
    quadraticChar (ZMod p) (centralBinom (h-i)) * quadraticChar (ZMod p) (centralBinom i) =
      quadraticChar (ZMod p) (-1) := by
  have hm := reverse_fact (show 2*i < p by omega)
  rw [pow_mul,neg_one_sq,one_pow,one_mul,show p-1-2*i=2*(h-i) by omega] at hm
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
  push_cast at he
  rw [char_central (by omega : 2*(h-i)<p),char_central (by omega : 2*i<p),←map_mul,
    he,ZMod.wilsons_lemma]

lemma reflection_pair {h i y : ℕ} (hh : 2*h+1=p) (hy : y≤h) (hi : i≤h)
    {C : ZMod p} (hc : C ≠ 0) :
    quadraticChar (ZMod p) ((↑(h-i : ℕ)-y) * (↑(centralBinom (h-i))*C)) *
    quadraticChar (ZMod p) (((i:ZMod p)-y) * (↑(centralBinom i)*C)) =
      quadraticChar (ZMod p) (((i:ZMod p)-y) * ((i:ZMod p)-↑(h-y:ℕ))) := by
  have parent : (↑(h-i:ℕ) : ZMod p)-y = -1*((i:ZMod p)-↑(h-y:ℕ)) := by
    rw [Nat.cast_sub hi,Nat.cast_sub hy];ring
  rw [parent]
  simp only [map_mul]
  have ref := char_reflection (p:=p) hh hi
  calc
    _ = (quadraticChar (ZMod p) (centralBinom (h-i)) * quadraticChar (ZMod p) (centralBinom i)) *
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) C ^ 2 *
      (quadraticChar (ZMod p) ((i:ZMod p)-y) * quadraticChar (ZMod p) ((i:ZMod p)-↑(h-y:ℕ))) := by ring
    _ = _ := by
      rw [ref,←sq,quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)),
        quadraticChar_sq_one hc,one_mul,one_mul]

lemma even_good {h y : ℕ} (hp : 43 ≤ p) (hh : 2*h+1=p) (hy : y≤h)
    {C : ZMod p} (hc : C≠0)
    (miss : ∀ d : ℕ, d≤h → d≠y →
      quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = -1)
    (v : ZMod p) (ve : v.val%2=0) (va : v≠↑(2*y:ℕ)) (vb : v≠↑(2*(h-y):ℕ)) :
    quadraticChar (ZMod p) ((v-↑(2*y:ℕ))*(v-↑(2*(h-y):ℕ))) = 1 := by
  let i := v.val/2
  have iv : (↑(2*i:ℕ) : ZMod p)=v := by rw [show 2*i=v.val by dsimp [i];omega,ZMod.natCast_zmod_val]
  have hi : i≤h := by have := v.val_lt; dsimp [i];omega
  have ine : i≠y := by intro he; exact va (he ▸ iv.symm)
  have jne : h-i≠y := by
    intro he
    exact vb (by rw [show h-y=i by omega,iv])
  have hx := reflection_pair hh hy hi hc
  rw [miss (h-i) (by omega) jne,miss i hi ine] at hx
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  rw [← iv,show (↑(2*i:ℕ)-↑(2*y:ℕ) : ZMod p)*(↑(2*i:ℕ)-↑(2*(h-y):ℕ)) =
      2^2*(((i:ZMod p)-y)*((i:ZMod p)-↑(h-y:ℕ))) by push_cast; ring]
  rw [map_mul,quadraticChar_sq_one' h2,one_mul,←hx]
  norm_num

theorem off_center {h y : ℕ} (hp : 43 ≤ p) (hh : 2*h+1=p) (hy : y≤h) (off : 2*y≠h)
    {C : ZMod p} (hc : C≠0) :
    ∃ d : ℕ, d≤h ∧ d≠y ∧ quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = 1 := by
  by_contra! contra
  have miss (d : ℕ) (hd : d≤h) (ne : d≠y) :
      quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = -1 := by
    have h1 : (d:ZMod p)-y ≠ 0 := sub_ne_zero.mpr (cast_neq (by omega) (by omega) ne)
    exact (quadraticChar_dichotomy (mul_ne_zero h1 (mul_ne_zero (central_unit (by omega)) hc))).resolve_left
      (contra d hd ne)
  by_cases sm : y<h-y
  · exact quad_parity_contradiction hp (by omega : 2*y+2*(h-y)+1=p) (by omega)
      (by omega) (by omega) (even_good hp hh hy hc miss)
  · apply quad_parity_contradiction hp (by omega : 2*(h-y)+2*y+1=p) (by omega)
      (by omega) (by omega)
    intro v hv hn hm
    rw [mul_comm]
    exact even_good hp hh hy hc miss v hv hm hn

end SquareSigns

open Nat ZMod
open A232898Aux.Digits
namespace SquareSigns

def Good (p n : ℕ) [Fact p.Prime] : Prop :=
  quadraticChar (ZMod p) n = 1

variable {p : ℕ} [Fact p.Prime]

lemma good_mul {m n : ℕ} (hm : Good p m) (hn : Good p n) : Good p (m*n) := by
  unfold Good at *
  rw [Nat.cast_mul,map_mul,hm,hn,mul_one]

lemma remove_left {m n : ℕ} (hm : Good p m) (h : Good p (m*n)) : Good p n := by
  unfold Good at *
  rwa [Nat.cast_mul,map_mul,hm,one_mul] at h

lemma remove_right {m n : ℕ} (hn : Good p n) (h : Good p (m*n)) : Good p m :=
  remove_left hn (by rwa [Nat.mul_comm])

lemma remove_square {m n : ℕ} (h : Good p (m*n^2)) : Good p m := by
  have ne : (n:ZMod p) ≠ 0 := by
    intro hn
    unfold Good at h
    rw [Nat.cast_mul,Nat.cast_pow,hn] at h
    simp at h
  apply remove_right _ h
  unfold Good
  rw [Nat.cast_pow,quadraticChar_sq_one' ne]

lemma good_fac {n : ℕ} (low : ∀ i, 0 < i → i≤n → Good p i) : Good p (n !) := by
  induction n with
  | zero => simp [Good]
  | succ n ih =>
    rw [factorial_succ]
    exact good_mul (low _ (by omega) (by omega)) (ih (fun i h b => low i h (by omega)))

lemma good_central {n : ℕ} (hn : 2*n<p) : Good p (centralBinom n) ↔ Good p ((2*n)!) := by
  unfold Good
  rw [char_central hn]

lemma small_certificate {y : ℕ} (hp : 43≤p) (hy : 4*y+1=p)
    (B : ∀ d : ℕ, d≤2*y → d≠y → Good p ((4*d+1)*centralBinom d)) :
    Good p 2 ∧ Good p 3 ∧ Good p 7 ∧ Good p 11 := by
  have prime : p.Prime := Fact.out
  have e11 : 11 ≠ y := by
    intro h; have he : p=45 := by omega
    rw [he] at prime; norm_num at prime
  have e12 : 12 ≠ y := by
    intro h; have he : p=49 := by omega
    rw [he] at prime; norm_num at prime
  have e14 : 14 ≠ y := by
    intro h; have he : p=57 := by omega
    rw [he] at prime; norm_num at prime
  let V := fun d : ℕ => (4*d+1)*centralBinom d
  have b2 : Good p (V 2) := B 2 (by omega) (by omega)
  have b4 : Good p (V 4) := B 4 (by omega) (by omega)
  have b5 : Good p (V 5) := B 5 (by omega) (by omega)
  have b6 : Good p (V 6) := B 6 (by omega) (by omega)
  have b11 : Good p (V 11) := B 11 (by omega) e11
  have b12 : Good p (V 12) := B 12 (by omega) e12
  have b14 : Good p (V 14) := B 14 (by omega) e14
  have b7 := good_mul b2 (good_mul b4 (good_mul b11 (good_mul b12 b14)))
  have bb := good_mul b5 (good_mul b6 b7)
  refine ⟨remove_square (n:=378) ?_,remove_square (n:=42) ?_,
    remove_square (n:=297145100397600) ?_,remove_square (n:=2620819785506832000) ?_⟩
  · have h := good_mul b2 b5
    norm_num [V,fast_binom,Nat.factorial] at h ⊢
    exact h
  · norm_num [V,fast_binom,Nat.factorial] at b5 ⊢
    exact b5
  · norm_num [V,fast_binom,Nat.factorial] at b7 ⊢
    exact b7
  · norm_num [V,fast_binom,Nat.factorial] at bb ⊢
    exact bb

lemma strong_center {y : ℕ} (hp : 43≤p) (hy : 4*y+1=p)
    (B : ∀ d : ℕ, d≤2*y → d≠y → Good p ((4*d+1)*centralBinom d)) :
    ∀ q : ℕ, 0<q → q≤2*y → Good p q := by
  obtain ⟨g2,g3,g7,g11⟩ := small_certificate hp hy B
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq bound
    have all (i : ℕ) (hi : 0 < i) (lt : i<q) : Good p i := ih i lt hi (by omega)
    have narrow (r : ℕ) (h1 : r%4=1) (h2 : r<p) (h3 : r<2*q+1) : Good p r := by
      let d := r/4
      have hd : 4*d+1=r := by dsimp [d];omega
      have hc := (good_central (p:=p) (by omega : 2*d<p)).mpr
        (good_fac (fun i hi bi => all i hi (by omega)))
      have hg := remove_right hc (B d (by omega) (by omega))
      rwa [hd] at hg
    by_cases h1 : q%4=1
    · exact narrow q h1 (by omega) (by omega)
    by_cases eq2 : q=2
    · exact eq2.symm ▸ g2
    by_cases eq3 : q=3
    · exact eq3.symm ▸ g3
    by_cases eq7 : q=7
    · exact eq7.symm ▸ g7
    by_cases eq11 : q=11
    · exact eq11.symm ▸ g11
    have even (r : ℕ) (h : r%2=0) (pos : 0<r) (lt : r<2*q) : Good p r := by
      have h' := good_mul g2 (all (r/2) (by omega) (by omega))
      rwa [show 2*(r/2)=r by omega] at h'
    have three (r : ℕ) (h : r%3=0) (pos : 0<r) (lt : r<3*q) : Good p r := by
      have h' := good_mul g3 (all (r/3) (by omega) (by omega))
      rwa [show 3*(r/3)=r by omega] at h'
    by_cases ev : q%2=0
    · exact even q ev hq (by omega)
    by_cases th : q%3=0
    · exact three q th hq (by omega)
    have large : 13≤q := by omega
    have g1 := even (q+1) (by omega) (by omega) (by omega)
    have gtw := narrow (q+2) (by omega) (by omega) (by omega)
    have gthr := even (q+3) (by omega) (by omega) (by omega)
    have fac (d : ℕ) (hd : d≤2*y) (h3 : (4*d+1)%3=0) (lt : 4*d+1<3*q) :
        Good p ((2*d)!) := by
      have h4 := three (4*d+1) h3 (by omega) lt
      have ne : d≠y := by
        intro e
        rw [e,hy] at h4
        simp [Good] at h4
      exact (good_central (by omega : 2*d<p)).mp (remove_left h4 (B d hd ne))
    have finish (g : Good p ((q+3)!)) : Good p q := by
      rw [factorial_succ (q+2),factorial_succ (q+1),factorial_succ q] at g
      have gq := remove_left g1 (remove_left gtw (remove_left gthr g))
      have gprev : Good p ((q-1)!) := good_fac (fun i hi bi => all i hi (by omega))
      rw [← Nat.mul_factorial_pred hq.ne'] at gq
      exact remove_right gprev gq
    by_cases h : q%3=1
    · have g := fac ((q+3)/2) (by omega) (by omega) (by omega)
      rw [show 2*((q+3)/2)=q+3 by omega] at g
      exact finish g
    · have g := fac ((q+5)/2) (by omega) (by omega) (by omega)
      rw [show 2*((q+5)/2)=q+5 by omega,factorial_succ (q+4),factorial_succ (q+3)] at g
      have g4 := three (q+4) (by omega) (by omega) (by omega)
      have g5 := even (q+5) (by omega) (by omega) (by omega)
      exact finish (remove_left g4 (remove_left g5 g))

end SquareSigns

open Nat ZMod
open A232898Aux.Digits
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

lemma central_square {y : ℕ} (hp : 43≤p) (hy : 4*y+1=p)
    {C : ZMod p} (hc : C≠0) :
    ∃ d : ℕ, d≤2*y ∧ d≠y ∧ quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = 1 := by
  by_contra! contra
  have miss (d : ℕ) (hd : d≤2*y) (ne : d≠y) :
      quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = -1 := by
    have h1 : (d:ZMod p)-y ≠ 0 := sub_ne_zero.mpr (cast_neq (by omega) (by omega) ne)
    exact (quadraticChar_dichotomy (mul_ne_zero h1 (mul_ne_zero (central_unit (by omega)) hc))).resolve_left
      (contra d hd ne)
  have hy' : 4*(y:ZMod p)+1=0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hy
    push_cast at h
    simpa using h
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  have marked (d : ℕ) (hd : d≤2*y) (ne : d≠y) :
      quadraticChar (ZMod p) (↑((4*d+1)*centralBinom d:ℕ) * C) = -1 := by
    rw [show (↑((4*d+1)*centralBinom d:ℕ) : ZMod p) * C =
        2^2*(((d:ZMod p)-y)*(↑(centralBinom d)*C)) by
          push_cast
          linear_combination ((centralBinom d : ZMod p)*C)*hy']
    rw [map_mul,quadraticChar_sq_one' h2,one_mul,miss d hd ne]
  have minus : quadraticChar (ZMod p) C = -1 := by
    simpa using marked 0 (by omega) (by omega)
  have B (d : ℕ) (hd : d≤2*y) (ne : d≠y) : Good p ((4*d+1)*centralBinom d) := by
    have h := marked d hd ne
    rw [map_mul,minus] at h
    unfold Good
    linarith
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have zn : z≠0 := by intro h; simp [h] at hz
  have half (z : ZMod p) (hs : z.val ≤ 2*y) (hn : z≠0) : quadraticChar (ZMod p) z = 1 := by
    have g := strong_center hp hy B z.val (Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr hn)) hs
    simpa only [Good,ZMod.natCast_zmod_val] using g
  by_cases small : z.val ≤ 2*y
  · rw [half _ small zn] at hz;norm_num at hz
  have hmin : quadraticChar (ZMod p) (-1) = 1 := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card];omega
  have hv := half (-z) (by rw [ZMod.neg_val,if_neg zn];omega) (neg_ne_zero.mpr zn)
  rw [show -z = (-1)*z by ring,map_mul,hmin,hz] at hv
  norm_num at hv

/-- For every shift in the lower half and every nonzero scaling factor,
the weighted central binomial half-block hits the nonzero squares. -/
theorem shifted_square {y : ℕ} (hp : 43≤p) (hy : 2*y < p) {C : ZMod p} (hc : C≠0) :
    ∃ d : ℕ, 2*d<p ∧ d≠y ∧ quadraticChar (ZMod p) (((d:ZMod p)-y)*(↑(centralBinom d)*C)) = 1 := by
  obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases mid : 2*y=h
  · obtain ⟨d,hd,ne,eq⟩ := central_square hp (by omega : 4*y+1=p) hc
    exact ⟨d,by omega,ne,eq⟩
  · obtain ⟨d,hd,ne,eq⟩ := off_center hp (by omega : 2*h+1=p) (by omega : y≤h) mid hc
    exact ⟨d,by omega,ne,eq⟩

theorem shifted_ratio_square {y : ℕ} (hp : 43≤p) (hy : 2*y < p) {C : ZMod p} (hc : C≠0) :
    ∃ d : ℕ, 2*d<p ∧ d≠y ∧ IsSquare (((d:ZMod p)-y)/(↑(centralBinom d)*C)) := by
  obtain ⟨d,hd,ne,eq⟩ := shifted_square hp hy hc
  have n1 : (d:ZMod p)-y ≠ 0 := sub_ne_zero.mpr (cast_neq (by omega) (by omega) ne)
  have n2 := mul_ne_zero (central_unit hd) hc
  refine ⟨d,hd,ne, (quadraticChar_one_iff_isSquare (div_ne_zero n1 n2)).mp ?_⟩
  rw [show ((d:ZMod p)-y)/(↑(centralBinom d)*C) =
      (((d:ZMod p)-y)*(↑(centralBinom d)*C)) * ((↑(centralBinom d)*C)⁻¹)^2 by field_simp]
  rw [map_mul,eq,quadraticChar_sq_one' (inv_ne_zero n2),one_mul]

end SquareSigns

open Nat ZMod
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

def W (p j : ℕ) : ZMod p := ↑((2*j+1)*centralBinom j:ℕ)

/-- All nonzero squares occur as quotients of the first half-block of W. -/
def SquareQuotients (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ z : ZMod p, z ≠ 0 → IsSquare z →
    ∃ b j : ℕ, 2*b+1 < p ∧ 2*j+1 < p ∧ W p b = z * W p j

lemma repair {x y : ℕ} (hp : 43≤p) (hx : 2*x<p) (hy : 2*y<p)
    (cover : SquareQuotients p) :
    ∃ d b j : ℕ, 2*d < p ∧ 2*b+1 < p ∧ 2*j+1 < p ∧
      SquareResidues.U j * d ≡ SquareResidues.U j * y +
        SquareResidues.U b * (centralBinom d * centralBinom x) [MOD p] := by
  obtain ⟨d,hd,ne,sq⟩ := shifted_ratio_square hp hy (central_unit hx)
  have dn : (d:ZMod p)-y ≠ 0 := sub_ne_zero.mpr (cast_neq (by omega) (by omega) ne)
  have c := mul_ne_zero (central_unit (p:=p) hd) (central_unit hx)
  obtain ⟨b,j,hb,hj,eq⟩ := cover _ (div_ne_zero dn c) sq
  refine ⟨d,b,j,hd,hb,hj,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  change (↑(SquareResidues.U b) : ZMod p) =
    (((d:ZMod p)-y)/(↑(centralBinom d)*centralBinom x))*↑(SquareResidues.U j) at eq
  rw [eq,mul_right_comm _ (↑(SquareResidues.U j):ZMod p)
    ((centralBinom d:ZMod p)*centralBinom x),div_mul_cancel₀ _ c]
  ring

lemma high_digit_hit {x y : ℕ} (hx : x<p) (hy : y<p) (carry : p ≤ 2*x ∨ p ≤ 2*y) :
    SquareResidues.Hit p x y := by
  have prime : p.Prime := Fact.out
  have pos := prime.pos
  let r := x + p*y
  have hr : r < p^2 := SquareResidues.small_two_digits hx hy
  let k := p^2*(p-1) + r
  have hlarge : 2 ≤ p := prime.two_le
  have decomp : k + p^2 = p^3 + r := by
    rw [show k+p^2 = p^2*(p-1+1)+r by dsimp [k];ring, Nat.sub_add_cancel (by omega),pow_succ p 2]
  have bound : k < p^3 := by omega
  have p2 : 2*p^2 ≤ p^3 := by
    rw [show p^3=p*p^2 by ring]
    exact Nat.mul_le_mul_right _ hlarge
  have low : k % p = x := by
    rw [show k=p*(p*(p-1)+y)+x by dsimp [k,r];ring,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hx]
  have mod2 : k % (p^2) = r := by
    dsimp only [k]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  obtain ⟨i,ipos,ism,iv⟩ : ∃ i : ℕ, 0 < i ∧ i<3 ∧ p^i ≤ k%p^i + k%p^i := by
    rcases carry with c|c
    · exact ⟨1,by decide,by decide,by rw [pow_one,low];omega⟩
    · refine ⟨2,by decide,by decide,?_⟩
      rw [mod2]
      unfold r
      nlinarith [Nat.mul_le_mul_left p c]
  have dv : p^2 ∣ centralBinom k := by
    apply (prime.pow_dvd_iff_le_factorization (centralBinom_pos k).ne').mpr
    have bound2 := A232898Aux.Carries.carries_bound (witness:=k) prime {i,3} (by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact ⟨ipos,iv⟩
      · rw [Nat.mod_eq_of_lt bound];omega)
    rw [Finset.card_pair (by omega : i≠3)] at bound2
    exact bound2
  have short : 2*k ≤ (p^2)^2+6 := by
    have full : p*p^3=(p^2)^2 := by ring
    have a := Nat.mul_le_mul_right k hlarge
    have b := Nat.mul_lt_mul_of_pos_left bound pos
    omega
  have p3 := pow_pos pos 3
  refine ⟨k,by omega,short,?_⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod,mod2]

theorem prime_square_of_square_quotients (hp : 43≤p) (cover : SquareQuotients p)
    (r : ℕ) (hr : r<p^2) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ (centralBinom k+k) % (p^2) = r := by
  let x := r%p
  let y := r/p
  have pp : p.Prime := Fact.out
  have hx : x<p := Nat.mod_lt _ pp.pos
  have hy : y<p := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by rwa [←pow_two])
  have hit : SquareResidues.Hit p x y := by
    by_cases high : p≤2*x ∨ p≤2*y
    · exact high_digit_hit hx hy high
    obtain ⟨d,b,j,hd,hb,hj,key⟩ :=
      repair hp (by omega : 2*x<p) (by omega : 2*y<p) cover
    exact SquareResidues.ratio_hit pp (by omega) hy hd hb hj key
  unfold SquareResidues.Hit x y at hit
  rwa [Nat.mod_add_div] at hit

lemma W_rec (j : ℕ) :
    ((j:ZMod p)+1)*W p (j+1) = (4*((j:ZMod p)+1)+2)*W p j := by
  have hh := congrArg (fun n : ℕ => (n : ZMod p)) (SquareResidues.U_step j)
  unfold W
  unfold SquareResidues.U at hh
  push_cast at hh ⊢
  exact hh

lemma last_central {h : ℕ} (hh : 2*h+1=p) :
    (centralBinom h:ZMod p) = (-1 : ZMod p)^h := by
  have prime : p.Prime := Fact.out
  have ne : (h ! : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (prime.coprime_iff_not_dvd.mp (prime.coprime_factorial_of_lt (by omega)))
  have rev := A232898Aux.Digits.reverse_fact (show h<p by omega)
  rw [show p-1-h=h by omega,show p-1=2*h by omega] at rev
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr rev
  push_cast at he
  apply mul_right_cancel₀ (pow_ne_zero 2 ne)
  calc
    _ = (↑((2*h)!):ZMod p) := by
      rw [←A232898Aux.Digits.double_fac,Nat.cast_mul,Nat.cast_pow]
    _ = (-1 : ZMod p)^h * (↑(h !):ZMod p)^2 := by
      rw [sq,he,←mul_assoc,←sq,←pow_mul,mul_comm h,pow_mul,neg_one_sq,one_pow,one_mul]

lemma W_reflect {h : ℕ} (hh : 2*h+1=p) (j : ℕ) (hj : j<h) :
    4*(16:ZMod p)^j * W p (h-1-j) = -(↑(centralBinom h):ZMod p) * W p j := by
  have hf : 2*(h:ZMod p)+1=0 := by
    have hf := congrArg (fun n : ℕ => (n:ZMod p)) hh
    push_cast at hf
    simpa using hf
  induction j with
  | zero =>
    have hs : h * centralBinom h = 2 * ((2*(h-1)+1)*centralBinom (h-1)) := by
      simpa only [Nat.sub_add_cancel (by omega : 1≤h),mul_assoc] using succ_mul_centralBinom_succ (h-1)
    have he := congrArg (fun n : ℕ => (n:ZMod p)) hs
    change (↑(h*centralBinom h:ℕ):ZMod p)=↑(2*((2*(h-1)+1)*centralBinom (h-1)):ℕ) at he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at he
    have h0 : W p 0 = 1 := by simp [W]
    rw [Nat.sub_zero,pow_zero,mul_one,h0,mul_one]
    unfold W
    linear_combination -2*he + (↑(centralBinom h):ZMod p)*hf
  | succ j ih =>
    have he := ih (by omega)
    let a := h-1-(j+1)
    have ha : a+1=h-1-j := by dsimp [a];omega
    have hb : (↑a:ZMod p)+(j:ZMod p)+2=h := by
      have h0 : a+j+2=h := by dsimp [a];omega
      have h1 := congrArg (fun n : ℕ => (n : ZMod p)) h0
      push_cast at h1
      exact h1
    have rec1 := W_rec (p:=p) a
    rw [ha] at rec1
    have rec2 := W_rec (p:=p) j
    have eq : 16*((j:ZMod p)+1)*W p a=(4*((j:ZMod p)+1)+2)*W p (h-1-j) := by
      linear_combination 4*rec1 - (4*W p (h-1-j)-16*W p a)*hb -
        (2*W p (h-1-j)-8*W p a)*hf
    have pos : ((j:ZMod p)+1)≠0 := by
      rw [←Nat.cast_add_one]
      exact nz_cast (by omega) (by omega)
    apply mul_left_cancel₀ pos
    rw [pow_succ]
    change _ * (_ * W p a) = _
    linear_combination 4*(16:ZMod p)^j*eq + (4*((j:ZMod p)+1)+2)*he +
      (↑(centralBinom h):ZMod p)*rec2

end SquareSigns

open Nat ZMod
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

/-- For primes such that 16 has order (p−1)/2, reflected pairs of upper
digits already give every nonzero square. -/
theorem reflected_cover (hp : 43≤p) (ord : orderOf (16:ZMod p) = p/2) :
    SquareQuotients p := by
  obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have m : 2*h+1=p := by omega
  have f : p/2=h := by omega
  rw [f] at ord
  have nz : NeZero h := ⟨by omega⟩
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz_cast (by decide : 0<2) (by omega : 2<p)
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast nz_cast (by decide : 0<4) (by omega : 4<p)
  have prim : IsPrimitiveRoot (16:ZMod p) h := IsPrimitiveRoot.iff_orderOf.mpr ord
  have odd : Odd h := by
    rw [Nat.odd_iff]
    by_contra! even
    have lt : h/2 < h := by omega
    have pos : 0 < h/2 := by omega
    have ff := ZMod.pow_card_sub_one_eq_one h2
    have ht : (16:ZMod p)^(h/2)=1 := by
      rw [show (16:ZMod p)=2^4 by norm_num,←pow_mul,show 4*(h/2)=p-1 by omega]
      exact ff
    have := orderOf_le_of_pow_eq_one pos ht
    omega
  intro z nez sz
  have full : IsSquare ((4:ZMod p)*z) := (show IsSquare (4:ZMod p) from ⟨2,by norm_num⟩).mul sz
  have pow := (FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n];omega)
    (mul_ne_zero h4 nez)).mp full
  rw [ZMod.card,f] at pow
  obtain ⟨j,lt,eq⟩ := prim.eq_pow_of_pow_eq_one
    (show ((4*z)⁻¹)^h=1 by rw [inv_pow,pow,inv_one])
  refine ⟨h-1-j,j,by omega,by omega,?_⟩
  have ref := W_reflect m j lt
  rw [last_central m,odd.neg_one_pow,neg_neg,one_mul,eq] at ref
  calc
    _ = z * (4*(4*z)⁻¹ * W p (h-1-j)) := by
      rw [←mul_assoc,←mul_assoc,mul_comm z 4,mul_inv_cancel₀ (mul_ne_zero h4 nez),one_mul]
    _ = z * W p j := congrArg (z*·) ref

theorem prime_square_of_order (hp : 43≤p) (ord : orderOf (16:ZMod p) = p/2)
    (r : ℕ) (hr : r<p^2) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ (centralBinom k+k) % (p^2) = r :=
  prime_square_of_square_quotients hp (reflected_cover hp ord) r hr

end SquareSigns

/-!
# A second sufficient condition for the square modulus
A short quotient list may leave a small exceptional set. Consecutive
values of (i−y)/(C c_i) satisfy a quadratic equation in i, so no
ordered pair of nonzero values occurs more than twice.
-/

open Nat ZMod Finset
namespace SquareSigns
variable {p : ℕ} [Fact p.Prime]

lemma three_roots {a b c x y z : ZMod p}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 := by
  have ded (w : ZMod p) (ne : x≠w) (hw : a*w^2+b*w+c=0) : a*(x+w)+b=0 := by
    apply (mul_eq_zero.mp (show (x-w)*(a*(x+w)+b)=0 by linear_combination hx-hw)).resolve_left
    exact sub_ne_zero.mpr ne
  have u := ded y hxy hy
  have v := ded z hxz hz
  have az : a = 0 := (mul_eq_zero.mp (show a*(y-z)=0 by linear_combination u-v)).resolve_right
    (sub_ne_zero.mpr hyz)
  exact ⟨az,by simpa [az] using u⟩

def candidate (C : ZMod p) (y i : ℕ) := ((i:ZMod p)-y) / ((centralBinom i:ZMod p)*C)

lemma candidate_nonzero {C : ZMod p} (hC : C≠0) {i y : ℕ} (hi : 2*i < p)
    (hy : 2*y<p) (ne : i≠y) : candidate C y i ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (cast_neq (by omega) (by omega) ne))
    (mul_ne_zero (central_unit hi) hC)

lemma candidate_quadratic {C a b : ZMod p} (hC : C≠0)
    {i y : ℕ} (hi : 2*(i+1) < p)
    (ha : candidate C y i = a) (hb : candidate C y (i+1) = b) :
    (a-4*b)*(i:ZMod p)^2 + ((2-(y:ZMod p))*a-(2-4*(y:ZMod p))*b)*(i:ZMod p)
      + ((1-(y:ZMod p))*a+2*b*y) = 0 := by
  have n := mul_ne_zero (central_unit (p:=p) (by omega : 2*i < p)) hC
  have n' := mul_ne_zero (central_unit hi) hC
  have e := (div_eq_iff n).mp ha
  have f := (div_eq_iff n').mp hb
  rw [Nat.cast_add,Nat.cast_one] at f
  have rec1 := congrArg (fun n : ℕ => (n:ZMod p)) (succ_mul_centralBinom_succ i)
  push_cast at rec1
  have eq : a * ((i:ZMod p)+1)*((i:ZMod p)+1-y) =
      b * 2 * (2*(i:ZMod p)+1)*((i:ZMod p)-y) := by
    rw [e,f]
    linear_combination a*b*C*rec1
  linear_combination eq

/-- A set containing all nonzero digit candidates cannot have fewer
than sqrt((p−5)/4) elements. -/
theorem candidate_count {C : ZMod p} (hp : 43≤p) (hC : C≠0) {y : ℕ} (hy : 2*y<p)
    (T : Finset (ZMod p))
    (cover : ∀ i : ℕ, 2*i < p → i ≠ y → candidate C y i ∈ T) :
    p ≤ 4*T.card^2+5 := by
  let h := p/2
  let S := ((Finset.range h).erase y).erase (y-1)
  let f := fun i : ℕ => (candidate C y i,candidate C y (i+1))
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := odd
  have hs (i : ℕ) (hi : i∈S) : 2*(i+1)<p ∧ i≠y ∧ i+1≠y := by
    simp only [S,h,mem_erase,mem_range] at hi
    omega
  have hf : ∀ i ∈ S, f i ∈ T ×ˢ T := by
    intro i hi
    obtain ⟨b,e,g⟩ := hs i hi
    exact mem_product.mpr ⟨cover i (by omega) e,cover (i+1) b g⟩
  have len : p ≤ 2*S.card + 5 := by
    have h1 := pred_card_le_card_erase (s:=Finset.range h) (a:=y)
    have h2 := pred_card_le_card_erase (s:=(Finset.range h).erase y) (a:=y-1)
    rw [card_range] at h1
    change _ ≤ S.card at h2
    have eq : 2*h+1=p := by dsimp [h];omega
    omega
  by_contra! fail
  have short : (T ×ˢ T).card * 2 < S.card := by rw [card_product];rw [sq] at fail;omega
  obtain ⟨⟨a,b⟩,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf short
  obtain ⟨i,j,k,hI,hJ,hK,ij,ik,jk⟩ := two_lt_card_iff.mp many
  have info (z : ℕ) (hz : z ∈ S.filter (fun t => f t = (a,b))) :
      z<p ∧ b≠0 ∧
      (a-4*b)*(z:ZMod p)^2 + ((2-(y:ZMod p))*a-(2-4*(y:ZMod p))*b)*(z:ZMod p)
      + ((1-(y:ZMod p))*a+2*b*y) = 0 := by
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    obtain ⟨bnd,_,ne⟩ := hs z hz
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    exact ⟨by omega,e2 ▸ candidate_nonzero hC bnd hy ne,
      candidate_quadratic hC bnd e1 e2⟩
  obtain ⟨bi,nb,qi⟩ := info i hI
  obtain ⟨bj,_,qj⟩ := info j hJ
  obtain ⟨bk,_,qk⟩ := info k hK
  obtain ⟨top,mid⟩ := three_roots (cast_neq bi bj ij) (cast_neq bi bk ik) (cast_neq bj bk jk) qi qj qk
  have six : (6:ZMod p) ≠ 0 := by exact_mod_cast nz_cast (by decide : 0<6) (by omega : 6<p)
  exact mul_ne_zero six nb (by linear_combination mid-(2-(y:ZMod p))*top)

theorem prime_square_of_small_complement (hp : 43≤p) (T : Finset (ZMod p))
    (small : 4*T.card^2+5 < p)
    (cover : ∀ z : ZMod p, z≠0 → z∉T →
      ∃ b j : ℕ, 2*b+1 < p ∧ 2*j+1 < p ∧ W p b = z * W p j)
    (r : ℕ) (hr : r<p^2) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ (centralBinom k+k) % (p^2) = r := by
  let x := r%p
  let y := r/p
  have pp : p.Prime := Fact.out
  have hx : x<p := Nat.mod_lt _ pp.pos
  have hy : y<p := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by rwa [←pow_two])
  have hit : SquareResidues.Hit p x y := by
    by_cases high : p≤2*x ∨ p≤2*y
    · exact high_digit_hit hx hy high
    have hl : 2*x<p := by omega
    have hm : 2*y<p := by omega
    have hu := central_unit (p:=p) hl
    have not_all := mt (candidate_count hp hu hm T) (not_le.mpr small)
    push Not at not_all
    obtain ⟨d,hd,ne,no⟩ := not_all
    obtain ⟨b,j,hb,hj,eq⟩ := cover _ (candidate_nonzero hu hd hm ne) no
    apply SquareResidues.ratio_hit (d:=d) (b:=b) (j:=j) pp hl hy hd hb hj
    have c := mul_ne_zero (central_unit (p:=p) hd) hu
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    change (↑(SquareResidues.U b) : ZMod p) =
      (((d:ZMod p)-y)/(↑(centralBinom d)*centralBinom x))*↑(SquareResidues.U j) at eq
    rw [eq,mul_right_comm _ (↑(SquareResidues.U j):ZMod p)
      ((centralBinom d:ZMod p)*centralBinom x),div_mul_cancel₀ _ c]
    ring
  unfold SquareResidues.Hit x y at hit
  rwa [Nat.mod_add_div] at hit

end SquareSigns
