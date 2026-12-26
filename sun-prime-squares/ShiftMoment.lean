import OrderBridge

/-!
# From a complete second moment to coverage in Sun's interval

The parameter E bounds the second moment of the short shifted sum divided
by K². Its estimate using the Weil character bound is a paper argument.
-/
noncomputable section
open Finset ZMod Real SquareSigns
namespace OrderBridge
variable {p : ℕ} [Fact p.Prime]

lemma norm_le_one (χ : DirichletCharacter ℂ p) (z : ZMod p) : ‖χ z‖ ≤ 1 := by
  by_cases h : z=0
  · subst z; rw [MulChar.map_zero,norm_zero];norm_num
  have hp := (Fact.out : p.Prime).two_le
  have eq := congrArg (fun t : ZMod p => ‖χ t‖) (ZMod.pow_card_sub_one_eq_one h)
  rw [map_pow,map_one,norm_pow,norm_one] at eq
  exact le_of_pow_le_pow_left₀ (by omega : p-1≠0) zero_le_one (eq.le.trans_eq (one_pow _).symm)

def correction (s : ℕ) (z : ZMod p) : ZMod p :=
  ∏ j ∈ Finset.range s, (z+j+1)/(4*(z+j)+2)

def shifted (χ : DirichletCharacter ℂ p) (y s : ℕ) (z : ZMod p) : ℂ :=
  χ ((z+s-y) * correction s z)

def MomentEstimate (p K : ℕ) [Fact p.Prime] (E : ℝ) : Prop :=
  ∀ y : ℕ, 2*y<p → ∀ χ : DirichletCharacter ℂ p, χ≠1 →
    ∑ z : ZMod p, ‖∑ s ∈ Finset.range K, shifted χ y s z‖^2 ≤ (K:ℝ)^2 * E

lemma correction_mul {n s : ℕ} (h : 2*(n+s)<p) :
    correction s (n:ZMod p) * (↑(Nat.centralBinom (n+s)):ZMod p) = n.centralBinom := by
  induction s with
  | zero => simp [correction]
  | succ s ih =>
    have m := ih (by omega)
    have u := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ (n+s))
    push_cast at u
    have root : (2:ZMod p)≠0 := by
      have h1 : 2<p := by omega
      exact_mod_cast nz_cast (by decide : 0<2) h1
    have odd : 2*((n:ZMod p)+s)+1≠0 := by
      have f := nz_cast (p:=p) (by omega : 0<2*(n+s)+1) (by omega : 2*(n+s)+1<p)
      push_cast at f
      exact f
    have den : 4*((n:ZMod p)+s)+2≠0 := by
      rw [show 4*((n:ZMod p)+s)+2=2*(2*((n:ZMod p)+s)+1) by ring]
      exact mul_ne_zero root odd
    have c : (((n:ZMod p)+s+1)/(4*((n:ZMod p)+s)+2)) * (Nat.centralBinom (n+s+1):ZMod p)
        = (Nat.centralBinom (n+s):ZMod p) := by
      rw [div_mul_eq_mul_div,div_eq_iff den]
      linear_combination u
    rw [show n+(s+1)=n+s+1 by omega,correction,prod_range_succ,mul_assoc,c]
    exact m

lemma shift_eq (χ : DirichletCharacter ℂ p) {y n s : ℕ} {c : ZMod p} (nc : c≠0)
    (sm : 2*(n+s)<p) :
    χ (candidate c y (n+s)) =
      χ (((n.centralBinom:ZMod p)*c)⁻¹) * shifted χ y s (n:ZMod p) := by
  have u := central_unit (p:=p) sm
  have v := central_unit (p:=p) (by omega : 2*n<p)
  have a := correction_mul (p:=p) sm
  rw [shifted,← map_mul,candidate,Nat.cast_add]
  congr 1
  field_simp
  linear_combination -((n:ZMod p)+s-y)*a

lemma offset_loss {K N L s : ℕ} (h : L+K=N+1) (hs : s<K)
    (A : ℕ → ℂ) (hA : ∀ n, ‖A n‖ ≤ 1) :
    ‖(∑ d ∈ Finset.range N, A d) - ∑ n ∈ Finset.range L, A (n+s)‖ ≤ (K:ℝ)-1 := by
  let J := (Finset.range L).image (fun n : ℕ => n+s)
  have inj : Function.Injective (fun n : ℕ => n+s) := fun _ _ e => Nat.add_right_cancel e
  have sub : J ⊆ Finset.range N := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hn;omega)
  have size : ((Finset.range N) \ J).card=K-1 := by
    rw [card_sdiff_of_subset sub]
    unfold J
    rw [card_image_of_injective _ inj,card_range,card_range]
    omega
  have rewrite_sum : ∑ n ∈ Finset.range L, A (n+s) = ∑ i ∈ J, A i :=
    (sum_image (f:=A) (Function.Injective.injOn inj)).symm
  rw [rewrite_sum,←sum_sdiff_eq_sub sub]
  calc
    _ ≤ ∑ n ∈ (Finset.range N) \ J, ‖A n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ (Finset.range N) \ J, (1:ℝ) := sum_le_sum (fun n _ => hA n)
    _ = _ := by rw [sum_const,nsmul_eq_mul,size,mul_one,Nat.cast_sub (by omega),Nat.cast_one]

lemma second_moment_to_interval {K L : ℕ} {E : ℝ}
    (len : L ≤ p) (hE : 0≤E) (f : ZMod p → ℂ) (A : ℕ → ℂ)
    (le : ∀ n ∈ Finset.range L, ‖A n‖ ≤ ‖f (n:ZMod p)‖)
    (moment : ∑ z : ZMod p, ‖f z‖^2 ≤ (K:ℝ)^2 * E) :
    ‖∑ n ∈ Finset.range L, A n‖ ≤ K*√((L:ℝ)*E) := by
  have inj : Set.InjOn (fun n : ℕ => (n:ZMod p)) ↑(Finset.range L) := by
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_contra ne
    exact cast_neq (by omega : i<p) (by omega : j<p) ne eq
  have bound : ∑ n ∈ Finset.range L, ‖A n‖^2 ≤ (K:ℝ)^2 * E := by
    apply le_trans _ moment
    calc
      _ ≤ ∑ n ∈ Finset.range L, ‖f (n:ZMod p)‖^2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (le n hn) 2
      _ = ∑ z ∈ (Finset.range L).image (fun n : ℕ => (n:ZMod p)), ‖f z‖^2 :=
        (sum_image (f:=fun z => ‖f z‖^2) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
  refine (norm_sum_le _ _).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq (Finset.range L) (fun _ => (1:ℝ)) (fun n => ‖A n‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg L)).trans_eq (by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; ring))

lemma shifted_bound (hp : 43≤p) {K : ℕ} (hk : 1≤K) (short : K≤p/2)
    {E : ℝ} (hE : 0≤E) (estimate : MomentEstimate p K E) :
    TransferBound p ((K:ℝ)-1 + √((↑(p/2+2-K:ℕ):ℝ)*E)) := by
  intro y hy c nc χ ne
  let L := p/2+2-K
  let N := p/2+1
  have len : L+K = N+1 := by unfold L N; omega
  let A := fun d => χ (candidate c y d)
  let F := fun z : ZMod p => ∑ s ∈ Finset.range K, shifted χ y s z
  let G := fun n : ℕ => ∑ s ∈ Finset.range K, A (n+s)
  let S := ∑ d ∈ Finset.range N, A d
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨h,hh⟩ := odd
  have cmp (n : ℕ) (hn : n ∈ Finset.range L) : ‖G n‖ ≤ ‖F (n:ZMod p)‖ := by
    have hn' := mem_range.mp hn
    have g : G n = χ (((n.centralBinom:ZMod p)*c)⁻¹) * F (n:ZMod p) := by
      dsimp only [G,F,A]
      rw [mul_sum]
      exact sum_congr rfl (fun s hs => shift_eq χ nc
        (by have := mem_range.mp hs; unfold N at len;omega))
    rw [g,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _ _)
  have part := second_moment_to_interval (show L≤p by unfold L;omega) hE F G cmp
    (estimate y hy χ ne)
  have err : ‖(K:ℂ)*S - ∑ n ∈ Finset.range L, G n‖ ≤ (K:ℝ)*((K:ℝ)-1) := by
    dsimp only [G]
    rw [sum_comm, show (K:ℂ)*S=∑ _ ∈ Finset.range K, S by rw [sum_const,card_range,nsmul_eq_mul],
      ←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range K, ((K:ℝ)-1) := sum_le_sum fun s hs =>
        offset_loss len (mem_range.mp hs) A (fun _ => norm_le_one _ _)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have fin := norm_sub_norm_le ((K:ℂ)*S) (∑ n ∈ Finset.range L, G n)
  rw [norm_mul,Complex.norm_natCast] at fin
  change ‖S‖ ≤ (K:ℝ)-1+√((L:ℝ)*E)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<K by exact_mod_cast (by omega : 0<K))
  linarith

end OrderBridge
