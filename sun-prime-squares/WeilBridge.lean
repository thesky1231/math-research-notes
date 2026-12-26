import ShiftMoment

/-!
# The finite implication from pairwise complete character estimates
The sole analytic input in this file is the explicit inequality in
WeilPairs. The paper proves that inequality by the Weil bound.
-/
noncomputable section
open scoped ComplexConjugate
open Finset ZMod Real
namespace OrderBridge
variable {p : ℕ} [Fact p.Prime]

def err (p s t : ℕ) : ℝ := (2*((s:ℝ)-t)+1)*√(p:ℝ) + 2*t

def WeilPairs (p K : ℕ) [Fact p.Prime] : Prop :=
  ∀ y : ℕ, 2*y<p → ∀ χ : DirichletCharacter ℂ p, χ≠1 →
  ∀ s t : ℕ, s<K → t<s →
    ‖∑ z : ZMod p, shifted χ y s z * conj (shifted χ y t z)‖ ≤ err p s t

def averageError (p K : ℕ) : ℝ :=
  (p:ℝ)/K + (((K:ℝ)-1)*(2*K+5))/(3*K)*√(p:ℝ) +
    2*((K:ℝ)-1)*(K-2)/(3*K)

def directError (p K : ℕ) : ℝ :=
  (K:ℝ)*p + ((K:ℝ)*(K-1)*(2*K+5))/3*√(p:ℝ) +
    2*(K:ℝ)*(K-1)*(K-2)/3

omit [Fact p.Prime] in
lemma sum_indices (k : ℕ) :
    ∑ i ∈ Finset.range k, (i:ℝ) = (k:ℝ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_add_one];ring

omit [Fact p.Prime] in
lemma err_total (p k : ℕ) :
    ∑ t ∈ Finset.range k, err p k t =
       (k:ℝ)*(k+2)*√(p:ℝ) + (k:ℝ)*(k-1) := by
  unfold err
  simp_rw [show ∀ t : ℕ, (2*((k:ℝ)-t)+1)*√(p:ℝ) + 2*t =
    (2*(k:ℝ)+1)*√(p:ℝ) + (2-2*√(p:ℝ))*t from fun t => by ring]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum,sum_indices]
  ring

omit [Fact p.Prime] in
lemma direct_succ (p k : ℕ) :
    directError p (k+1) = directError p k + p +
      2 * ∑ t ∈ Finset.range k, err p k t := by
  rw [err_total]
  unfold directError
  push_cast
  ring

lemma sum_norm_expand (A : ℕ → ZMod p → ℂ) (k : ℕ) :
    (∑ z : ZMod p, ‖∑ s ∈ Finset.range (k+1), A s z‖^2) =
      (∑ z : ZMod p, ‖∑ s ∈ Finset.range k, A s z‖^2) +
      (∑ z : ZMod p, ‖A k z‖^2) +
      2 * ∑ t ∈ Finset.range k, (∑ z : ZMod p, A k z * conj (A t z)).re := by
  simp_rw [Complex.re_sum]
  rw [sum_comm (s:=Finset.range k) (t:=(univ:Finset (ZMod p))) (f:=fun t z =>
    (A k z * conj (A t z)).re),mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_range_succ,add_comm _ (A k z)]
  rw [Complex.sq_norm,Complex.normSq_add,←Complex.sq_norm,←Complex.sq_norm]
  rw [map_sum,mul_sum,Complex.re_sum,add_comm (‖A k z‖^2)]

lemma direct_bound {K : ℕ} (weil : WeilPairs p K)
    {y : ℕ} (hy : 2*y<p) {χ : DirichletCharacter ℂ p} (ne : χ≠1) :
    ∑ z : ZMod p, ‖∑ s ∈ Finset.range K, shifted χ y s z‖^2 ≤ directError p K := by
  induction K with
  | zero => simp [directError]
  | succ K ih =>
    have prev : WeilPairs p K := by
      intro y' hy' c nc s t h1 h2
      exact weil y' hy' c nc s t (by omega) h2
    have diag : ∑ z : ZMod p, ‖shifted χ y K z‖^2 ≤ (p:ℝ) := by
      calc
        _ ≤ ∑ _ : ZMod p, (1:ℝ)^2 := sum_le_sum fun z _ =>
          pow_le_pow_left₀ (by positivity) (norm_le_one _ _) 2
        _ = _ := by simp [ZMod.card]
    rw [sum_norm_expand,direct_succ]
    refine add_le_add (add_le_add (ih prev) diag) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine sum_le_sum fun t ht => ?_
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (weil y hy χ ne K t (by omega) (mem_range.mp ht)))

lemma moment_of_weil {K : ℕ} (hk : 1≤K) (weil : WeilPairs p K) :
    MomentEstimate p K (averageError p K) := by
  intro y hy χ ne
  refine (direct_bound weil hy ne).trans_eq ?_
  have nz : (K:ℝ)≠0 := by exact_mod_cast (by omega : K≠0)
  unfold directError averageError
  field_simp

omit [Fact p.Prime] in
lemma average_nonneg (p : ℕ) {K : ℕ} (hk : 2≤K) : 0≤averageError p K := by
  have h2 : 2≤(K:ℝ) := by exact_mod_cast hk
  have h1 : 1≤(K:ℝ) := by linarith
  unfold averageError
  positivity

def packet (p K : ℕ) : ℝ :=
  (K:ℝ) - 1 + √((↑(p/2+2-K:ℕ):ℝ)*averageError p K)

theorem cover_from_weil (hp : 43≤p) {K : ℕ} (hk : 2≤K) (short : K≤p/2)
    (weil : WeilPairs p K)
    (rank : (↑(p-1-orderOf (16:ZMod p):ℕ):ℝ)*packet p K <
      (orderOf (16:ZMod p):ℝ)*(↑(p/2:ℕ):ℝ)) : Full p :=
  full_of_characters hp
    (shifted_bound hp (by omega : 1≤K) short (average_nonneg p hk) (moment_of_weil (by omega) weil))
    rank

end OrderBridge
