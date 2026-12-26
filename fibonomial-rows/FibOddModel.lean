import FibDegreeParity

/-!
# The unbalanced pair of odd Lucas classes

When 3 does not divide the half-degree, the two odd groups have
sizes k and k+1. At the smaller group's own center the reduced
polynomial after scaling is X^(2k) and the constant has exact
two-adic valuation 2.
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

lemma block_eleven_plus : Blocks (lin 11 4) 3 (1+X) := by
  intro a b c ha hb hc
  have hh := ((linear_add a 11 4 2 (by norm_num; omega) (by decide)).mul
    (linear_one b 11 4 0 (by norm_num; omega) (by decide))).mul
    (linear_one c 11 4 1 (by norm_num; omega) (by decide))
  simpa using hh

lemma block_eleven_minus : Blocks (lin (-11) (-4)) 3 X := by
  intro a b c ha hb hc
  have hh := ((linear_one a (-11) (-4) 1 (by norm_num; omega) (by decide)).mul
    (linear_one b (-11) (-4) 0 (by norm_num; omega) (by decide))).mul
    (linear_X c (-11) (-4) 2 (by norm_num; omega) (by decide))
  simpa using hh

lemma begin_odd (k : ℕ) :
    ∃ t : ℤ, (t=1 ∨ t=11) ∧
      Scale (M (3*k+1) (lin t 4)) (3*k+2) ((1+X)^(k+1)) ∧
      Scale (M (3*k+1) (lin (-t) (-4))) (3*k+1) (X^k) := by
  obtain ⟨_,h⟩ := w_groups k
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · refine ⟨11,Or.inr rfl,?_,?_⟩
    · rw [M_succ,pow_succ]
      exact (block_eleven_plus.scale k).mul
        (linear_add _ 11 4 2 (by norm_num; omega) (by decide))
    rw [M_succ]
    simpa using (block_eleven_minus.scale k).mul
      (linear_one (w (3*k)) (-11) (-4) 1 (by norm_num; omega) (by decide))
  refine ⟨1,Or.inl rfl,?_,?_⟩
  · rw [M_succ,pow_succ]
    exact (block_one_plus.scale k).mul
      (linear_add _ 1 4 2 (by norm_num; omega) (by decide))
  rw [M_succ]
  simpa using (block_one_minus.scale k).mul
    (linear_one (w (3*k)) (-1) (-4) 1 (by norm_num; omega) (by decide))

lemma odd_products {m : ℕ} (h3 : ¬3 ∣ m) :
    ∃ (k : ℕ) (t : ℤ), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
      Scale (M m (lin t 4)) (3*k+2) ((1+X)^(k+1)) ∧
      Scale (M m (-(lin t 4))) (3*k+1) (X^k) := by
  obtain ⟨k,hr⟩ := residual_cases m
  obtain ⟨t,ht,ha,hb⟩ := begin_odd k
  refine ⟨k,t,ht,?_,?_⟩
  · unfold oddCount evenCount
    omega
  rw [show -(lin t 4)=lin (-t) (-4) by simp [lin,add_comm]]
  rcases hr with rfl | rfl | rfl
  · exact (h3 (dvd_mul_right _ _)).elim
  · exact ⟨ha,hb⟩
  obtain ⟨_,hw⟩ := extra k
  have ht' : t%2=1 := by omega
  rw [M_succ (3*k+1),M_succ (3*k+1)]
  constructor
  · simpa using ha.mul (linear_one (w (3*k+1)) t 4 0 (by norm_num; omega) (by decide))
  simpa using hb.mul (linear_one (w (3*k+1)) (-t) (-4) 0 (by norm_num; omega) (by decide))

lemma odd_model {m : ℕ} (hm : 10 < m) (h3 : ¬3 ∣ m) :
    ∃ (k : ℕ) (t : ℤ) (J : ℤ[X]), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
      (Phi (Q m)).comp (lin (t^2) (2^3)) = C ((2 : ℤ)^(6*k+1)) * J ∧
      red J = X^(2*k) ∧ ∃ z : ℤ, J.eval 0=4*z ∧ (z : ZMod 2) ≠ 0 := by
  obtain ⟨k,t,ht,hk,hp,hn⟩ := odd_products h3
  obtain ⟨B,hb,hb'⟩ := hp
  obtain ⟨A,ha,ha'⟩ := hn
  let S : ℤ[X] := C t*X+2*X^2
  have hsmod : red S=X := by
    have ht2 : (t : ZMod 2)=1 := by rcases ht with rfl | rfl <;> decide
    unfold S
    rw [map_add,map_mul,red_C,red_X,ht2,C_1,one_mul,map_mul,red_two,zero_mul,add_zero]
  have hS : (lin (t^2) (2^3)).comp S = (lin t 4)^2 := by
    simp only [lin, add_comp, mul_comp, X_comp, S, map_pow]
    norm_num
    ring
  have hc : (C ((2 : ℤ)^(3*k+1)))^2 = 2*C ((2 : ℤ)^(6*k+1)) := by
    rw [← map_pow, ← pow_mul, show (3*k+1)*2 = (6*k+1)+1 by omega,
      pow_succ', map_mul, map_ofNat]
  have hh : ((Phi (Q m)).comp (lin (t^2) (2^3))).comp S =
      C ((2 : ℤ)^(6*k+1)) * (A^2+4*B^2) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [comp_assoc,hS,norm_products,hb,ha,pow_succ' (2 : ℤ) (3*k+1),
      map_mul C, map_ofNat, mul_pow, mul_pow, mul_pow _ A 2, hc]
    ring
  obtain ⟨J,hJ,hJs⟩ := pullback_scaling (by rw [hsmod];simp) hh
  have hred := congrArg red hJs
  rw [red_comp,hsmod,comp_X,map_add,map_pow,map_mul,ha',show (4 : ℤ[X]) = 2*2 by norm_num,
    map_mul,red_two,zero_mul,zero_mul,add_zero,← pow_mul,mul_comm k 2] at hred
  have h0 : (M m (-lin t 4)).eval 0 = 0 := by
    unfold M
    rw [eval_prod]
    rcases ht with rfl | rfl
    · apply prod_eq_zero (mem_range.mpr (by omega : 0 < m))
      simp [lin,w0]
    apply prod_eq_zero (mem_range.mpr (by omega : 2 < m))
    simp [lin,show w 2 = 11 by decide]
  rw [ha,eval_mul,eval_C] at h0
  have hA := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))
  refine ⟨k,t,J,ht,hk,hJ,hred,B.eval 0 ^ 2,?_,?_⟩
  · have he := congrArg (Polynomial.eval 0) hJs
    simpa [S,hA] using he
  rw [Int.cast_pow,← red_eval,Int.cast_zero,hb']
  simp

end FibRoot.Triples.Gap
