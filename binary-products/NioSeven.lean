import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Seven-bit blocks in the difference problem for A289194

The low three bits use the directed eight-cycle matrix. The next four
use a rank-twelve circulant over the field with seventeen elements.
-/

namespace NioSeven
open Finset

-- The bit convention follows the A289194 statement by Sudharsan Rajendiran.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/statements/oeis-a289194.lean
def NoIsolatedOne (x : ℕ) : Prop :=
  ∀ i : ℕ, x.testBit i = true → (x.testBit (i + 1) = true ∨ (0 < i ∧ x.testBit (i - 1) = true))


-- The binary concatenation argument adapts the bit tests of @Cameron-Lyons.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a289194.R3.H2.lean#L21-L67

private def bits (d : ℕ) : Bool := d &&& ((d <<< 1) ||| (d >>> 1)) == d

private theorem of_bits {d : ℕ} (ok : bits d = true) : NoIsolatedOne d := by
  have h := beq_iff_eq.mp ok
  intro i hi
  have check := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_or, hi, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  rw [Nat.add_comm] at check
  exact check.symm

private theorem concat {a d : ℕ} (high : NoIsolatedOne a) (low : NoIsolatedOne d)
    (small : d < 128) : NoIsolatedOne (128*a+d) := by
  have shift : NoIsolatedOne (128*a) := by
    change NoIsolatedOne (2^7*a)
    intro i hi
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases high _ hi.2 with right | ⟨pos,left⟩
    · left
      rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by rwa [show i+1-7=i-7+1 by omega]⟩
    · right
      refine ⟨by omega,?_⟩
      rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega,by rwa [show i-1-7=i-7-1 by omega]⟩
  change NoIsolatedOne (2^7*a+d)
  rw [Nat.two_pow_add_eq_or_of_lt (show d < 2^7 from small)]
  intro i hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with h | h
  · rcases shift i h with r | ⟨pos,l⟩
    · exact Or.inl (by simp [Nat.testBit_or,r])
    · exact Or.inr ⟨pos,by simp [Nat.testBit_or,l]⟩
  · rcases low i h with r | ⟨pos,l⟩
    · exact Or.inl (by simp [Nat.testBit_or,r])
    · exact Or.inr ⟨pos,by simp [Nat.testBit_or,l]⟩

private def digit (x : ℕ) : ℕ → Fin 128
  | 0 => ⟨x%128, Nat.mod_lt _ (by decide)⟩
  | i+1 => digit (x/128) i

private def lo (x : Fin 128) : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
private def hi (x : Fin 128) : Fin 16 := ⟨x.val / 8, by omega⟩

private abbrev K := ZMod 17
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def b8 (a b : Fin 8) : K :=
  if a=b then 1 else if (a.val+1)%8=b.val then -1 else 0

private def b16 (a b : Fin 16) : K :=
  match (a.val + 16 - b.val)%16 with
  | 0 | 15 => 1
  | 7 | 14 => -1
  | _ => 0

private def entry (a b : Fin 128) : K :=
  b8 (lo a) (lo b) * b16 (hi a) (hi b)

-- The two possible incoming borrows are checked separately.
set_option maxHeartbeats 4000000 in
private theorem step :
    ∀ a b : Fin 128, entry a b ≠ 0 →
      bits ((a.val+128-b.val)%128) = true ∧ bits ((a.val+127-b.val)%128) = true := by
  decide +kernel

private theorem subtract (m u v : ℕ) (hu : u < 128^m) (hv : v < 128^m) (le : v ≤ u)
    (ok : ∀ i < m, entry (digit u i) (digit v i) ≠ 0) :
    NoIsolatedOne (u-v) ∧ NoIsolatedOne (u-v-1) := by
  induction m generalizing u v with
  | zero =>
    simp only [pow_zero] at hu hv
    rw [show u-v=0 by omega]
    simp [NoIsolatedOne]
  | succ m ih =>
    rw [pow_succ] at hu hv
    obtain ⟨a,b⟩ := ih (u/128) (v/128) (by omega) (by omega) (by omega)
      (fun i hi => by simpa only [digit] using ok (i+1) (by omega))
    obtain ⟨p,q⟩ := step _ _ (ok 0 (by omega))
    simp only [digit] at p q
    have finish (z : ℕ) (h : z = u-v ∨ z = u-v-1) (bottom : bits (z%128) = true) :
        NoIsolatedOne z := by
      have upper : z/128 = u/128-v/128 ∨ z/128 = u/128-v/128-1 := by omega
      have high : NoIsolatedOne (z/128) := upper.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)
      have out := concat high (of_bits bottom) (Nat.mod_lt _ (by decide))
      rwa [Nat.div_add_mod] at out
    constructor
    · apply finish _ (Or.inl rfl)
      rwa [show (u-v)%128=(u%128+128-v%128)%128 by omega]
    by_cases e : u=v
    · simp [e,NoIsolatedOne]
    apply finish _ (Or.inr rfl)
    rwa [show (u-v-1)%128=(u%128+127-v%128)%128 by omega]

private def q8 (j : Fin 7) (b : Fin 8) : K :=
  if b = j.castSucc then 1 else if b = 7 then -1 else 0

private theorem f8 :
    ∀ a b : Fin 8, (∑ j : Fin 7, b8 a j.castSucc * q8 j b) = b8 a b := by
  decide +kernel

private def incl (i : Fin 12) : Fin 16 := ⟨i.val,by omega⟩

-- The last four columns of the 16-cycle matrix in terms of its first twelve.
private def q16 (j : Fin 12) (b : Fin 16) : K :=
  match b.val with
  | 12 => ![1,2,6,14,1,16,0,16,16,14,11,2] j
  | 13 => ![2,5,14,0,16,16,16,15,14,10,2,15] j
  | 14 => ![15,15,10,3,15,1,16,1,0,3,5,15] j
  | 15 => ![15,11,3,16,1,0,1,1,3,6,15,1] j
  | _ => if b=incl j then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem f16 :
    ∀ a b : Fin 16, (∑ j : Fin 12, b16 a (incl j) * q16 j b) = b16 a b := by
  decide +kernel

private abbrev Index := Fin 7 × Fin 12

private def row (a : Fin 128) (j : Index) : K :=
  b8 (lo a) j.1.castSucc * b16 (hi a) (incl j.2)

private def col (j : Index) (b : Fin 128) : K :=
  q8 j.1 (lo b) * q16 j.2 (hi b)

private theorem factor (a b : Fin 128) : (∑ j : Index, row a j * col j b) = entry a b := by
  unfold entry
  rw [← f8,← f16, Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [row,col]
  ac_rfl


/-- Exponential estimate supplied by the directed digit test. -/
theorem difference {m : ℕ} (A : Finset ℕ)
    (bounds : ∀ a ∈ A, a < 128^m) (large : 84^m < A.card) :
    ∃ u ∈ A, ∃ v ∈ A, v < u ∧ NoIsolatedOne (u-v) := by
  classical
  by_contra! avoid
  let L : Matrix A (Fin m → Index) K :=
    Matrix.of fun u x => ∏ i : Fin m, row (digit u.val i.val) (x i)
  let R : Matrix (Fin m → Index) A K :=
    Matrix.of fun x v => ∏ i : Fin m, col (x i) (digit v.val i.val)
  have eval (u v : A) : (L*R) u v =
      ∏ i : Fin m, entry (digit u.val i.val) (digit v.val i.val) := by
    simp only [Matrix.mul_apply,L,R,Matrix.of_apply,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin m) (j : Index) =>
      row (digit u.val i.val) j * col j (digit v.val i.val))]
    simp only [factor]
  have tri : (L*R).IsUpperTriangular := by
    intro u v h
    change v.val < u.val at h
    by_contra ne
    rw [eval] at ne
    apply avoid u.val u.property v.val v.property h
    exact (subtract m _ _ (bounds _ u.property) (bounds _ v.property) h.le
      (fun i hi => (Finset.prod_ne_zero_iff.mp ne) ⟨i,hi⟩ (mem_univ _))).1
  have det : (L*R).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    simp [eval,entry,b8,b16]
  have unit : IsUnit (L*R) := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [det])
  have rank := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  rw [Matrix.rank_of_isUnit _ unit] at rank
  have : A.card ≤ 84^m := by simpa [Fintype.card_fun,Fintype.card_prod,Index] using rank
  omega

theorem small_multiple {x m : ℕ} (hx : 0 < x) (size : x*84^m < 128^m) :
    ∃ y : ℕ, 0 < y ∧ y ≤ 84^m ∧ NoIsolatedOne (x*y) := by
  let f := fun i : ℕ => x*i
  let A := (range (84^m+1)).image f
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left hx h
  have bounds : ∀ a ∈ A, a < 128^m := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (Nat.mul_le_mul_left x (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt size
  have card : 84^m < A.card := by simp [A,Finset.card_image_of_injective _ inj]
  obtain ⟨u,hu,v,hv,lt,ok⟩ := difference A bounds card
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  have ji : j < i := lt_of_not_ge (fun h => lt.not_ge (Nat.mul_le_mul_left x h))
  have lim := mem_range.mp hi
  exact ⟨i-j,by omega,by omega,by rw [Nat.mul_sub]; exact ok⟩

private theorem growth (m : ℕ) : (m+84)*84^m ≤ 84*128^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (m*84^m),Nat.zero_le (84^m)]

/-- An explicit fixed power bound. -/
theorem cutoff {x : ℕ} (hx : 0 < x) :
    ∃ m : ℕ, x*84^m < 128^m ∧ 84^m ≤ 84*x^11 := by
  have exists_m : ∃ m : ℕ, x*84^m < 128^m := by
    refine ⟨84*x,?_⟩
    have := growth (84*x)
    have hp : 0 < 84^(84*x) := by positivity
    nlinarith
  let m := Nat.find exists_m
  have size : x*84^m < 128^m := Nat.find_spec exists_m
  refine ⟨m,size,?_⟩
  cases hm : m with
  | zero => have : 0 < x^11 := by positivity
            simp only [pow_zero]
            omega
  | succ k =>
    have prior : 128^k ≤ x*84^k := le_of_not_gt (Nat.find_min exists_m
      (show k < m by omega))
    have mul : 84^k * (84^k)^11 ≤ x^11 * (84^k)^11 := by
      calc
        _ = (84^12)^k := by rw [← pow_mul, mul_comm k 11, pow_mul 84 11 k,
                              show 84^12 = 84*84^11 by decide, mul_pow]
        _ ≤ (128^11)^k := Nat.pow_le_pow_left (by decide) k
        _ = (128^k)^11 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (x*84^k)^11 := Nat.pow_le_pow_left prior 11
        _ = _ := mul_pow _ _ _
    have hk := Nat.le_of_mul_le_mul_right mul (by positivity : 0 < (84^k)^11)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ hk

theorem polynomial {x : ℕ} (hx : 0 < x) :
    ∃ y : ℕ, 0 < y ∧ y ≤ 84*x^11 ∧ NoIsolatedOne (x*y) := by
  obtain ⟨m,size,lim⟩ := cutoff hx
  obtain ⟨y,pos,le,h⟩ := small_multiple hx size
  exact ⟨y,pos,le.trans lim,h⟩

private theorem thin (S A : Finset ℕ) (hz : 0 ∈ S) :
    ∃ B ⊆ A, A.card ≤ B.card * S.card ∧
      ∀ u ∈ B, ∀ v ∈ B, v < u → u-v ∉ S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let a := A.min' ha
      have mem : a ∈ A := A.min'_mem ha
      let U := S.image (a+·)
      have hit : a ∈ U := mem_image.mpr ⟨0,hz,rfl⟩
      have sm : A \ U ⊂ A := by
        refine ⟨sdiff_subset,fun h => ?_⟩
        exact (mem_sdiff.mp (h mem)).2 hit
      obtain ⟨B,sb,ct,ind⟩ := ih _ sm
      have prop (v : ℕ) (hv : v ∈ B) : v ∈ A ∧ v ∉ U := mem_sdiff.mp (sb hv)
      have mn (v : ℕ) (hv : v ∈ B) : a ≤ v := A.min'_le v (prop v hv).1
      have ab : a ∉ B := fun h => (prop a h).2 hit
      refine ⟨insert a B,insert_subset mem (sb.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem ab,Nat.succ_mul]
        apply (card_le_card_sdiff_add_card (s := A) (t := U)).trans
        exact Nat.add_le_add ct Finset.card_image_le
      intro u hu v hv lt
      rcases mem_insert.mp hu with rfl | hu
      · rcases mem_insert.mp hv with rfl | hv
        · omega
        exact (lt.not_ge (mn v hv)).elim
      rcases mem_insert.mp hv with rfl | hv
      · exact fun h => (prop u hu).2 (mem_image.mpr ⟨u-a,h,Nat.add_sub_of_le (mn u hu)⟩)
      exact ind u hu v hv lt
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨∅,by simp⟩

/-- A uniform lower bound on the number of compatible multipliers, counting zero. -/
theorem count {x Y m : ℕ} (hx : 0 < x) (lim : x*Y < 128^m)
    (S : Finset ℕ) (contains : ∀ y ≤ Y, NoIsolatedOne (x*y) → y ∈ S) :
    Y+1 ≤ 84^m * S.card := by
  have hz := contains 0 (Nat.zero_le _) (by simp [NoIsolatedOne])
  obtain ⟨B,sb,ct,ind⟩ := thin S (range (Y+1)) hz
  rw [card_range] at ct
  have small (i) (hi : i ∈ B) : i ≤ Y := Nat.le_of_lt_succ (mem_range.mp (sb hi))
  apply ct.trans
  apply Nat.mul_le_mul_right
  by_contra! large
  have inj : Function.Injective (fun i => x*i) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hx h
  let A := B.image (fun i => x*i)
  have bounds : ∀ a ∈ A, a < 128^m := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (Nat.mul_le_mul_left x (small _ hi)).trans_lt lim
  have card : 84^m < A.card := by simpa [A,Finset.card_image_of_injective _ inj] using large
  obtain ⟨u,hu,v,hv,lt,ok⟩ := difference A bounds card
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have ji : j < i := lt_of_not_ge (fun h => lt.not_ge (Nat.mul_le_mul_left x h))
  apply ind i hi j hj ji
  exact contains (i-j) ((Nat.sub_le i j).trans (small _ hi)) (by rw [Nat.mul_sub]; exact ok)

/-- A fresh compatible value avoiding any prescribed finite set. -/
theorem fresh {x : ℕ} (hx : 0 < x) (F : Finset ℕ) :
    ∃ y : ℕ, 0 < y ∧ y ∉ F ∧ y ≤ 84*x^11*(F.card+1)^12 ∧ NoIsolatedOne (x*y) := by
  let k := F.card+1
  have pos : 0 < k := Nat.succ_pos _
  obtain ⟨m,size,lim⟩ := cutoff (Nat.mul_pos hx pos)
  let Y := 84^m*k
  have small : x*Y < 128^m := by
    rw [show x*Y=x*k*84^m by dsimp [Y]; ac_rfl]
    exact size
  have hi : Y ≤ 84*x^11*k^12 := by
    exact (Nat.mul_le_mul_right k lim).trans_eq (by ring)
  by_contra! avoid
  have cover : ∀ y ≤ Y, NoIsolatedOne (x*y) → y ∈ insert 0 F := by
    intro y hy good
    by_cases eq : y=0
    · exact mem_insert.mpr (Or.inl eq)
    by_contra out
    exact avoid y (Nat.pos_of_ne_zero eq) (fun h => out (mem_insert_of_mem h))
      (hy.trans hi) good
  have cc := count hx small _ cover
  have le : (insert 0 F).card ≤ k := Finset.card_insert_le _ _
  exact (Nat.not_succ_le_self Y) (cc.trans (Nat.mul_le_mul_left _ le))

private theorem half {x : ℕ} (h : NoIsolatedOne (2*x)) : NoIsolatedOne x := by
  intro i hi
  have bit (j : ℕ) : (2*x).testBit (j+1) = x.testBit j := by
    change (2^1*x).testBit (j+1) = _
    rw [Nat.testBit_two_pow_mul]
    simp
  rcases h (i+1) ((bit i).trans hi) with r | ⟨_,l⟩
  · exact Or.inl (by rwa [bit] at r)
  · rw [Nat.add_sub_cancel] at l
    cases i with
    | zero => simp at l
    | succ k => exact Or.inr ⟨by omega,by simpa only [Nat.add_sub_cancel,bit] using l⟩

private theorem unshift {x : ℕ} (e : ℕ) (h : NoIsolatedOne (2^e*x)) :
    NoIsolatedOne x := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    exact ih (half h)

set_option maxHeartbeats 900000 in
/-- Exclude whole odd-part classes with only a logarithmic loss. -/
theorem odd_fresh {x : ℕ} (hx : 0 < x) (F : Finset ℕ) :
    let L := 256 * (Nat.clog 2 (x*(F.card+1)) + 1)
    ∃ y : ℕ, Odd y ∧ y ∉ F ∧ y ≤ 84*x^11*(L*(F.card+1))^12 ∧ NoIsolatedOne (x*y) := by
  intro L
  let k := Nat.clog 2 (x*(F.card+1))
  have lg : x*(F.card+1) ≤ 2^k := Nat.le_pow_clog (by decide) _
  have lpos : 1 ≤ L := by dsimp [L]; omega
  have len : L ≤ 2^(8+k) := by
    rw [pow_add,show 2^8=256 by decide]
    exact Nat.mul_le_mul_left 256 (Nat.lt_two_pow_self (n := k))
  have high : 84*x^11*(L*(F.card+1))^12 < 2^L := by
    calc
      _ ≤ 2^7*x^12*(L*(F.card+1))^12 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_right hx (by decide)))
      _ = 2^7*(L*(x*(F.card+1)))^12 := by rw [mul_assoc,← mul_pow, Nat.mul_left_comm x L]
      _ ≤ 2^7*(2^(8+k)*2^k)^12 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul len lg) _)
      _ = 2^(7+(8+k+k)*12) := by rw [← pow_add,← pow_mul,← pow_add]
      _ < 2^L := Nat.pow_lt_pow_right (by decide) (by dsimp [L,k]; omega)
  let G := ((range L) ×ˢ F).image fun p => 2^p.1 * p.2
  obtain ⟨z,hz,out,bound,hg⟩ := fresh hx G
  have gc : G.card ≤ L * F.card := by
    dsimp only [G]
    exact card_image_le.trans_eq (by rw [card_product, card_range])
  have bc : G.card+1 ≤ L*(F.card+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have lim := bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bc _))
  obtain ⟨e,y,hy,eq⟩ := Nat.exists_eq_two_pow_mul_odd hz.ne'
  have ey : 2^e ≤ z := by rw [eq]; exact Nat.le_mul_of_pos_right _ hy.pos
  have yz : y ≤ z := by rw [eq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)
  have el : e < L := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (ey.trans_lt (lim.trans_lt high))
  refine ⟨y,hy,?_,yz.trans lim,?_⟩
  · exact fun f => out (mem_image.mpr ⟨(e,y),mem_product.mpr ⟨mem_range.mpr el,f⟩,eq.symm⟩)
  · apply unshift e
    rw [Nat.mul_left_comm,← eq]
    exact hg


end NioSeven
