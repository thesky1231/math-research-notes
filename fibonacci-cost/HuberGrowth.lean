import OMAReductions.R_oeis_a399743_R1
import Mathlib

/-! A quantitative consequence of the repunit certificate of
@connoranderson (open-math-agents PR #36770). -/

namespace HuberGrowth
open Finset

private theorem fib_double_index (k : ℕ) : 2^k ≤ Nat.fib (2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm := Nat.fib_mono (show 2*k+2 ≤ 2*k+2+1 by omega)
    rw [show 2*(k+1)+2 = (2*k+2)+2 by omega, Nat.fib_add_two, pow_succ]
    omega

private theorem fib_two_step_upper (i : ℕ) : Nat.fib (i+4) ≤ 3*Nat.fib (i+2) := by
  have hm := Nat.fib_mono (show i+1 ≤ i+2 by omega)
  rw [show i+4=(i+2)+2 by omega, Nat.fib_add_two, show i+2+1=(i+1)+2 by omega,
    Nat.fib_add_two (n := i+1)]
  have he : i+1+1=i+2 := by omega
  rw [he]
  omega

/-- Arbitrarily far out, every signed representation of the indicated Fibonacci
number in its own Pascal row has cost s satisfying n ≤ (6s)^(2 log₂(s)+e+2), with prescribed parity e.
In particular the cost exceeds exp(c sqrt(log n)) on a subsequence for a
positive constant c. The assertion still holds if overlaps are allowed. -/
theorem stretched_log_lower_by_parity (e : ℕ) (he : e≤1) (T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      n ≤ (6*(a.card+b.card))^(2*Nat.log 2 (a.card+b.card)+e+2) := by
  obtain ⟨p,hp,hpbig,x,y,_,_,hxy,hx,hy⟩ := Fib743.exists_split_prime (max T 8)
  have hpT : T<p := (Nat.le_max_left _ _).trans_lt hpbig
  have hp8 : 8<p := (Nat.le_max_right _ _).trans_lt hpbig
  have hex : ∃ j : ℕ, p < 2*Nat.fib (2*j+e+4) := by
    refine ⟨p,?_⟩
    have hh := Nat.le_fib_add_one (2*p+e+4)
    omega
  let k := Nat.find hex
  have hlarge : p < 2*Nat.fib (2*k+e+4) := Nat.find_spec hex
  have hsmall : 2*Nat.fib (2*k+e+2) ≤ p := by
    cases hk : k with
    | zero =>
      have h0 := Nat.fib_mono (show 2*0+e+2 ≤ 3 by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      rw [hf3] at h0
      omega
    | succ j =>
      have hj : j < Nat.find hex := by change j<k; omega
      have hn : ¬p < 2*Nat.fib (2*j+e+4) := Nat.find_min hex hj
      have eqn : 2*(j+1)+e+2=2*j+e+4 := by omega
      rw [eqn]
      exact Nat.le_of_not_gt hn
  let r : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ z => 1+p*z)
  have hz : r 0=0 := rfl
  have hs (i : ℕ) : r (i+1)=1+p*r i := rfl
  have hR (i : ℕ) : r i < p^i := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      rw [hs,pow_succ']
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      nlinarith
  have hl (i : ℕ) : p < r (i+2) := by
    induction i with
    | zero => simp [hs,hz]
    | succ i ih =>
      rw [hs (i+2)]
      nlinarith [Nat.mul_le_mul_right (r (i+2)) hp.one_le]
  have hpmod : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hmod (i : ℕ) : r i ≡ i [MOD 2] := by
    induction i with
    | zero => rw [hz]
    | succ i ih =>
      calc
        r (i+1) = 1+p*r i := hs i
        _ ≡ 1+1*i [MOD 2] := (Nat.ModEq.refl 1).add (hpmod.mul ih)
        _ = i+1 := by omega
  have par : r (2*k+e+2)%2=e := by
    have hh : r (2*k+e+2)%2=(2*k+e+2)%2 := hmod (2*k+e+2)
    omega
  refine ⟨r (2*k+e+2), hpT.trans (hl _), par, ?_⟩
  intro a b hab
  have hc := Fib743.repunit_cost hp r hz hs x y hxy hx hy (2*k+e+2) hsmall a b hab
  have pow_cost := (fib_double_index k).trans ((Nat.fib_mono (show 2*k+2≤2*k+e+2 by omega)).trans hc)
  have hspos : 0 < a.card+b.card := (Nat.two_pow_pos k).trans_le pow_cost
  have index_cost : k ≤ Nat.log 2 (a.card+b.card) :=
    (Nat.le_log_iff_pow_le (by decide) hspos.ne').2 pow_cost
  have p_cost : p ≤ 6*(a.card+b.card) := by
    have := fib_two_step_upper (2*k+e)
    omega
  exact (hR (2*k+e+2)).le.trans <| (Nat.pow_le_pow_left p_cost (2*k+e+2)).trans <|
    Nat.pow_le_pow_right (by positivity) (show 2*k+e+2 ≤ 2*Nat.log 2 (a.card+b.card)+e+2 by omega)

/-- Without specifying a parity, the even subfamily gives exponent 2 log₂(s)+2. -/
theorem stretched_log_lower (T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      n ≤ (6*(a.card+b.card))^(2*Nat.log 2 (a.card+b.card)+2) := by
  obtain ⟨n,hn,_,H⟩ := stretched_log_lower_by_parity 0 (by decide) T
  exact ⟨n,hn,by simpa using H⟩

/-- An explicit base-two version of the stretched-exponential lower bound. -/
theorem log_cost_square_by_parity (e : ℕ) (he : e≤1) (T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      Nat.log 2 n ≤ 2*(Nat.log 2 (a.card+b.card)+3)^2 := by
  obtain ⟨n,hn,hpar,H⟩ := stretched_log_lower_by_parity e he T
  refine ⟨n,hn,hpar,?_⟩
  intro a b hab
  have hs := H a b hab
  let s := a.card+b.card
  let L := Nat.log 2 s
  change n ≤ (6*s)^(2*L+e+2) at hs
  change Nat.log 2 n ≤ 2*(L+3)^2
  have hm : s < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h6 : 6*s ≤ 2^(L+4) := by
    rw [show L+4=(L+1)+3 by omega, pow_add]
    omega
  calc
    Nat.log 2 n ≤ Nat.log 2 ((2^(L+4))^(2*L+e+2)) :=
      Nat.log_mono_right (hs.trans (Nat.pow_le_pow_left h6 _))
    _ = (L+4)*(2*L+e+2) := by rw [←pow_mul,Nat.log_pow (by decide)]
    _ ≤ 2*(L+3)^2 := by
      have h := Nat.mul_le_mul_left (L+4) (show 2*L+e+2≤2*L+3 by omega)
      nlinarith

theorem log_cost_square (T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      Nat.log 2 n ≤ 2*(Nat.log 2 (a.card+b.card)+3)^2 := by
  obtain ⟨n,hn,_,H⟩ := log_cost_square_by_parity 0 (by decide) T
  exact ⟨n,hn,H⟩

open Filter Topology

private theorem polynomial_eventually_small (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, (2*(L+3)^2)^k ≤ 2^L := by
  have tend := tendsto_pow_const_div_const_pow_of_one_lt (2*k+1) (r:=2) (by norm_num)
  have ev := tend.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [ev, eventually_ge_atTop 3, eventually_ge_atTop (8^k)] with L hL h3 h8
  have hreal : (L:ℝ)^(2*k+1) < 2^L := (div_lt_one (by positivity)).1 hL
  have hNat : L^(2*k+1) ≤ 2^L := by exact_mod_cast hreal.le
  have hh := Nat.pow_le_pow_left (show L+3≤L+L by omega) 2
  have hbase : 2*(L+3)^2 ≤ 8*L^2 := by nlinarith
  calc
    (2*(L+3)^2)^k ≤ (8*L^2)^k := Nat.pow_le_pow_left hbase _
    _ = 8^k * L^(2*k) := by rw [mul_pow,pow_mul]
    _ ≤ L * L^(2*k) := Nat.mul_le_mul_right _ h8
    _ = L^(2*k+1) := by rw [pow_succ']
    _ ≤ 2^L := hNat

/-- There is no fixed polylogarithmic upper bound on the number of signed
Pascal entries needed for Fibonacci numbers. -/
theorem exceeds_every_log_power_by_parity (e : ℕ) (he : e≤1) (k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      (Nat.log 2 n)^k ≤ a.card+b.card := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (polynomial_eventually_small k)
  obtain ⟨n,hn,hpar,H⟩ := log_cost_square_by_parity e he (max T (2^(2*(M+3)^2+1)))
  have hnT := (Nat.le_max_left _ _).trans_lt hn
  have hp : 2^(2*(M+3)^2+1) < n := (Nat.le_max_right _ _).trans_lt hn
  have hnlog : 2*(M+3)^2+1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt (by omega))).2 hp.le
  refine ⟨n,hnT,hpar,?_⟩
  intro a b hab
  let s := a.card+b.card
  have hlog : Nat.log 2 n ≤ 2*(Nat.log 2 s+3)^2 := H a b hab
  have hl : M < Nat.log 2 s := by
    by_contra! bad
    have hpow := Nat.pow_le_pow_left (show Nat.log 2 s+3≤M+3 by omega) 2
    omega
  have hs : s≠0 := by intro eqs; simp [eqs] at hl
  exact (Nat.pow_le_pow_left hlog k).trans
    ((hM _ hl.le).trans (Nat.pow_log_le_self _ hs))

/-- Including an arbitrary leading constant, a fixed power of log₂ cannot
bound the minimum on all sufficiently large rows. -/
theorem no_polylog_bound_by_parity (e : ℕ) (he : e≤1) (C k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < a.card+b.card := by
  obtain ⟨n,hn,hpar,H⟩ := exceeds_every_log_power_by_parity e he (k+1) (max T (2^(C+1)))
  have hnT := (Nat.le_max_left _ _).trans_lt hn
  have hpow : 2^(C+1) < n := (Nat.le_max_right _ _).trans_lt hn
  have hlog : C+1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt (by omega))).2 hpow.le
  refine ⟨n,hnT,hpar,?_⟩
  intro a b hab
  have h := H a b hab
  rw [pow_succ'] at h
  exact (Nat.mul_lt_mul_of_pos_right (show C<Nat.log 2 n by omega)
    (pow_pos (by omega) k)).trans_le h

theorem no_polylog_bound (C k T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < a.card+b.card := by
  obtain ⟨n,hn,_,H⟩ := no_polylog_bound_by_parity 0 (by decide) C k T
  exact ⟨n,hn,H⟩

/-- The obstruction applies directly to the folded coefficient vectors in the
odd- and even-row exchange problems. -/
theorem folded_no_polylog_bound (e : ℕ) (he : e≤1) (C k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧ ∀ w : ℕ → ℤ,
      (∀ i ≤ n/2, (w i).natAbs ≤ if 2*i=n then 1 else 2) →
      (∑ i ∈ range (n/2+1), w i*(n.choose i : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < ∑ i ∈ range (n/2+1), (w i).natAbs := by
  obtain ⟨n,hn,hpar,H⟩ := no_polylog_bound_by_parity e he C k T
  refine ⟨n,hn,hpar,?_⟩
  intro w hw hval
  let B := ∑ i ∈ range (n/2+1), (w i).natAbs
  obtain ⟨a,b,_,ht,hc⟩ := (Fib743.folded_iff n (Nat.fib n) B).mp ⟨w,hw,hval,le_rfl⟩
  exact (H a b ht).trans_le hc

end HuberGrowth
