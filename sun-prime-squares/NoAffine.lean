import Mathlib

/-!
# Interpolation obstruction used for the short-quotient curves

Over any field of characteristic p > 4d, a nonzero polynomial of degree
at most 24 cannot satisfy the recurrence forced at d consecutive zeros
in the affine-monodromy alternative when d ≥ 53.

This proves the polynomial step of the short-quotient argument. The
geometric monodromy and curve estimates remain separate paper arguments.
-/

open Polynomial Finset
namespace QuotientInterpolation
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

lemma zero_from_samples (f : K[X]) (S : Finset ℕ) (r : ℕ → K)
    (inj : Set.InjOn r ↑S) (samples : ∀ i ∈ S, f.eval (r i)=0)
    (deg : f.natDegree < S.card) : f=0 := by
  classical
  by_contra nf
  have sub : (S.image r).val ⊆ f.roots := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a∈S.image r from ha)
    exact (mem_roots nf).mpr (samples i hi)
  have b := card_le_degree_of_subset_roots sub
  rw [card_image_of_injOn inj] at b
  exact not_le.mpr deg b

lemma no_affine_interpolation {d : ℕ} (hd : 53 ≤ d) (hp : 4*d<p)
    (g : K[X]) (degree : g.natDegree ≤ 24)
    (recurrence : ∀ i : ℕ, 1 ≤ i → i<d →
      g.eval ((i:K)+1) * (i:K)^12 * (2*(d:K)-2*i-1)^12 =
      g.eval (i:K) * ((d:K)-i)^12 * (2*(i:K)+1)^12) :
    g=0 := by
  let a : K[X] := C (2*(d:K)) - C 2 * X - C 1
  let b : K[X] := C (d:K) - X
  let c : K[X] := C 2 * X + C 1
  let F := g.comp (X+1) * X^12 * a^12 - g*b^12*c^12
  have ax : a.natDegree ≤ 1 := by
    unfold a
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans
        (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have bx : b.natDegree ≤ 1 := by
    unfold b
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have cx : c.natDegree ≤ 1 := by
    unfold c
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have deg : F.natDegree ≤ 48 := by
    have gy : (g.comp (X+1)).natDegree ≤ 24 := by
      apply natDegree_comp_le.trans
      exact (Nat.mul_le_mul degree ((natDegree_add_le _ _).trans
        (max_le (by simp : (X:K[X]).natDegree ≤ 1) (by simp : (1:K[X]).natDegree ≤ 1))))
        |>.trans (by decide)
    have po (u : K[X]) (l : u.natDegree ≤ 1) : (u^12).natDegree ≤ 12 := by
      simpa using natDegree_pow_le_of_le 12 l
    have pair (v u w : K[X]) (t : v.natDegree ≤ 24)
        (l : u.natDegree ≤ 1) (r : w.natDegree ≤ 1) :
        (v*u^12*w^12).natDegree ≤ 48 := by
      have b1 := natDegree_mul_le (p:=v) (q:=u^12)
      have b2 := natDegree_mul_le (p:=v*u^12) (q:=w^12)
      have b3 := po u l
      have b4 := po w r
      omega
    exact (natDegree_sub_le _ _).trans
      (max_le (pair _ X a gy (by simp) ax) (pair g b c degree bx cx))
  have val (x : K) : F.eval x =
      g.eval (x+1)*x^12*(2*(d:K)-2*x-1)^12 -
      g.eval x*((d:K)-x)^12*(2*x+1)^12 := by
    simp only [F,a,b,c,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_comp,eval_one]
  have vanish : F=0 := by
    apply zero_from_samples F (Ico 1 d) (fun n : ℕ => (n:K))
    · exact (CharP.natCast_injOn_Iio K p).mono (by
        intro n hn
        have := (mem_Ico.mp hn).2
        exact (by omega : n<p))
    · intro n hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp hn
      rw [val,recurrence n lo hi,sub_self]
    · rw [Nat.card_Ico]; omega
  have at_neg (i : ℕ) (hi : i≤24) : g.eval (-(i:K))=0 := by
    induction i with
    | zero =>
      have he := val 0
      have dn : (d:K)≠0 := (CharP.cast_eq_zero_iff K p d).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa [vanish,dn] using he
    | succ i ih =>
      have he := val (-((i+1:ℕ):K))
      rw [vanish,eval_zero,Nat.cast_succ,show -((i:K)+1)+1=-(i:K) by ring,ih (by omega)] at he
      have first : (d:K) - -((i:K)+1) ≠ 0 := by
        rw [show (d:K) - -((i:K)+1) = ↑(d+i+1:ℕ) by push_cast; ring]
        exact (CharP.cast_eq_zero_iff K p _).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have second : 2*(-((i:K)+1))+1 ≠ 0 := by
        rw [show 2*(-((i:K)+1))+1 = -↑(2*i+1:ℕ) by push_cast; ring]
        exact neg_ne_zero.mpr ((CharP.cast_eq_zero_iff K p _).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      rw [Nat.cast_succ]
      have hprod : g.eval (-((i:K)+1))*((d:K) - -((i:K)+1))^12*
          (2*(-((i:K)+1))+1)^12 = 0 := by simpa only [zero_mul,zero_sub,
            eq_neg_iff_add_eq_zero,zero_add] using he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
        (pow_ne_zero 12 second))).resolve_right (pow_ne_zero 12 first)
  apply zero_from_samples g (range 25) (fun n : ℕ => -(n:K))
  · intro i hi j hj eq
    have u := mem_range.mp hi
    have v := mem_range.mp hj
    exact CharP.natCast_injOn_Iio K p (by exact (by omega : i<p))
      (by exact (by omega : j<p)) (neg_injective eq)
  · intro i hi
    exact at_neg i (by have := mem_range.mp hi;omega)
  · rw [card_range];omega

end QuotientInterpolation
