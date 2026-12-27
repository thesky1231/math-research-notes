import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @thesky1231 with OpenAI Codex assistance.
-- SPDX-License-Identifier: Apache-2.0

/-!
# Signed simultaneous returns for OEIS A346308

A self-contained transcript of the new return arguments and a separate
sufficient condition for all three conclusions. The open recurrence
conditions are not assumed as axioms. The finite three-dimensional
counting experiment accompanying this note is independent of this file.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/statements/oeis-a346308.lean
-- Credit: @Interne52105110 for the original definitions and statement.
namespace BeattyData

/-- Membership in the Beatty sequence `floor(k r)`, `k ≥ 1`. -/
def InBeatty (r : ℝ) (m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ m = ⌊(k : ℝ) * r⌋₊

/-- A346308(n) for `n ≥ 1`: the `n`-th common term of the Beatty sequences of `√2` and `√3`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m : ℕ => InBeatty (Real.sqrt 2) m ∧ InBeatty (Real.sqrt 3) m) (n - 1)

/-- `d(n) = a(n) - floor(n √6)`. -/
noncomputable def d (n : ℕ) : ℤ :=
  (a n : ℤ) - ⌊(n : ℝ) * Real.sqrt 6⌋

open Real Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a346308.R2.lean#L45-L67
-- Credit: @damred
lemma event_iff {x : ℝ} (hx : 0 < x) (hirr : Irrational x) (n : ℕ) :
    InBeatty x n ↔ ⌊(n:ℝ)*(1/x)⌋ < ⌊((n:ℝ)+1)*(1/x)⌋ := by
  simp only [← div_eq_mul_one_div]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨h₁,h₂⟩ := (Nat.floor_eq_iff (show 0 ≤ (k:ℝ)*x by positivity)).mp he.symm
    have ht : n < (k:ℝ)*x := h₁.lt_of_ne ((hirr.natCast_mul hk.ne').ne_nat n).symm
    have h₃ := Int.floor_lt.mpr ((div_lt_iff₀ hx).mpr ht : (n:ℝ)/x < ((k:ℤ):ℝ))
    have h₄ := Int.le_floor.mpr ((le_div_iff₀ hx).mpr h₂.le : ((k:ℤ):ℝ) ≤ ((n:ℝ)+1)/x)
    exact h₃.trans_le h₄
  · intro h
    let l := ⌊((n:ℝ)+1)/x⌋
    have hl : (n:ℝ)/x < (l:ℝ) := Int.floor_lt.mp h
    have hk : 0 < l := by
      have : 0 < (l:ℝ) := lt_of_le_of_lt (by positivity) hl
      exact_mod_cast this
    let k := l.toNat
    have kk : 0 < k := by omega
    have e : (k:ℝ) = (l:ℝ) := by exact_mod_cast (show (k:ℤ)=l by omega)
    have u : (k:ℝ)*x ≤ n+1 := (le_div_iff₀ hx).mp (e.le.trans (Int.floor_le _))
    refine ⟨k,kk,((Nat.floor_eq_iff (by positivity : 0 ≤ (k:ℝ)*x)).mpr ⟨?_,?_⟩).symm⟩
    · rw [e]; exact ((div_lt_iff₀ hx).mp hl).le
    · exact u.lt_of_ne (by simpa using (hirr.natCast_mul kk.ne').ne_nat (n+1))

end BeattyData

/-!
A terminal block at a simultaneous return of the two rotations is
the initial block in reverse order, apart from its outermost letter.
The two one-sided tests below may be witnessed at different times.
-/
noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

abbrev hit (j : ℕ) := InBeatty (√2) j ∧ InBeatty (√3) j
def C (n : ℕ) := Nat.count hit n
def D (n : ℕ) : ℝ := (C n : ℝ) - n*(1/√6)
def small (x : ℝ) (t : ℕ) (δ : ℝ) := ∃ b : ℤ, |(t:ℝ)*(1/x)-b|<δ
def joint (t : ℕ) (δ : ℝ) := small (√2) t δ ∧ small (√3) t δ

lemma safe_floor {r : ℝ} (irr : Irrational r) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, 0 < j → j ≤ L → ∀ z : ℝ, |z| < δ →
      ⌊z-j*r⌋ = -⌊(j:ℝ)*r⌋-1 := by
  induction L with
  | zero => exact ⟨1,one_pos,by intros; omega⟩
  | succ L ih =>
    obtain ⟨d,hd,old⟩ := ih
    let x := ((L+1:ℕ):ℝ)*r
    have a : (⌊x⌋:ℝ) < x := (Int.floor_le _).lt_of_ne
      ((irr.natCast_mul (Nat.succ_ne_zero L)).ne_int _).symm
    have b := Int.lt_floor_add_one x
    refine ⟨min d (min (x-⌊x⌋) (⌊x⌋+1-x)),lt_min hd
      (lt_min (by linarith) (by linarith)),fun j hj up z hz => ?_⟩
    obtain ⟨u,v⟩ := lt_min_iff.mp hz
    by_cases e : j=L+1
    · subst j
      change ⌊z-x⌋ = -⌊x⌋-1
      obtain ⟨u,v⟩ := lt_min_iff.mp v
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [(abs_lt.mp u).2,(abs_lt.mp v).1]
    exact old j hj (by omega) z u

theorem palindrome {x : ℝ} (hx : 0 < x) (irr : Irrational x) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, L < t → small x t δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ L → (InBeatty x (t-1-j) ↔ InBeatty x j) := by
  have h : Irrational (1/x) := by rw [one_div];exact irr.inv
  obtain ⟨δ,pos,ok⟩ := safe_floor h (L+1)
  refine ⟨δ,pos,?_⟩
  rintro t ht ⟨b,hb⟩ j hj up
  let z := (t:ℝ)*(1/x)-b
  have e (k : ℕ) (hk : 0<k) (kl : k≤L+1) :
      ⌊((t:ℝ)-k)*(1/x)⌋ = -⌊(k:ℝ)*(1/x)⌋-1+b := by
    have a : ((t:ℝ)-k)*(1/x) = (z-k*(1/x)) + b := by unfold z;ring
    rw [a,Int.floor_add_intCast,ok _ hk kl _ hb]
  rw [event_iff hx irr,event_iff hx irr]
  have a : ((t-1-j:ℕ):ℝ) = t-((j+1:ℕ):ℝ) := by
    rw [show t-1-j=t-(j+1) by omega,Nat.cast_sub (by omega)]
  have d : ((t-1-j:ℕ):ℝ)+1 = t-(j:ℝ) := by rw [a];push_cast;ring
  rw [d,a,e _ (by omega) (by omega),e _ (by omega) (by omega),Nat.cast_add,Nat.cast_one]
  omega

theorem reflection (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, L < t → joint t δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ L → (hit (t-1-j) ↔ hit j) := by
  have i2 : Irrational (√2) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (2:ℕ) by decide +kernel))
  have i3 : Irrational (√3) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (3:ℕ) by decide +kernel))
  obtain ⟨a,pa,ha⟩ := palindrome (by positivity) i2 L
  obtain ⟨b,pb,hb⟩ := palindrome (by positivity) i3 L
  exact ⟨min a b,lt_min pa pb,by
    rintro t ht ⟨⟨p,hp⟩,⟨q,hq⟩⟩ j hj up
    exact and_congr (ha t ht ⟨p,(lt_min_iff.mp hp).1⟩ j hj up)
      (hb t ht ⟨q,(lt_min_iff.mp hq).2⟩ j hj up)⟩

theorem step (n : ℕ) : C (n+1)=C n + if hit n then 1 else 0 := by
  exact Nat.count_succ hit n

theorem block_identity {t L : ℕ} (ht : L < t)
    (eq : ∀ j : ℕ, 1 ≤ j → j ≤ L → (hit (t-1-j) ↔ hit j)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ L+1 → C (t-n)+C n=C (t-1)+C 1 := by
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro hn hu
    by_cases nz : n=0
    · subst n;rfl
    have a := ih (by omega) (by omega)
    have e := eq n (by omega) (by omega)
    rw [show t-(n+1)=t-1-n by omega,step n]
    rw [show t-n=t-1-n+1 by omega,step (t-1-n),if_congr e rfl rfl] at a
    omega

theorem exact_return (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, L < t → joint t δ →
      ∀ n : ℕ, 1 ≤ n → n ≤ L+1 → D (t-n)+D n=D (t-1)+D 1 := by
  obtain ⟨δ,hδ,e⟩ := reflection L
  refine ⟨δ,hδ,fun t ht jt n hn nl => ?_⟩
  have a := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (block_identity ht (e t ht jt) n hn nl)
  rw [Nat.cast_add,Nat.cast_add] at a
  unfold D
  rw [Nat.cast_sub (by omega : n≤t),Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
  linear_combination a

end BeattyReturn
end

/-!
One common shift works for every radius up to L. The bound on its size is
quadratic and its two translated blocks are reverse copies of one another.
-/
noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

def cut (L : ℕ) := (1:ℝ) / (12 * (L:ℝ))

lemma sep {a : ℕ} (ha : a=2 ∨ a=3) (irr : Irrational (√(a:ℝ))) {L j : ℕ}
    (hj : 0<j) (jl : j≤L) (m : ℤ) :
    cut L ≤ |(j:ℝ)*(1/√(a:ℝ)) - (m:ℝ)| := by
  have ap : (1:ℝ) < a := by rcases ha with rfl|rfl <;> norm_num
  have al : (a:ℝ) ≤ 3 := by rcases ha with rfl|rfl <;> norm_num
  have a0 : (0:ℝ)<a := by linarith
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have l : (1:ℝ)≤L := by exact_mod_cast (show 1 ≤ L by omega)
  have jl' : (j:ℝ)≤L := by exact_mod_cast jl
  have sq := Real.sq_sqrt a0.le
  have r : 1<√(a:ℝ) := by nlinarith [Real.sqrt_nonneg (a:ℝ)]
  let u := (j:ℝ)*(1/√(a:ℝ))
  have up : 0<u := by unfold u; positivity
  have ul : u ≤ (L:ℝ) := by
    unfold u
    rw [←div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  have ni : Irrational u := by
    unfold u
    rw [one_div]
    exact irr.inv.natCast_mul hj.ne'
  have eu : (a:ℝ)*u^2=(j:ℝ)^2 := by
    unfold u
    rw [mul_pow,div_pow,one_pow,sq]
    field_simp
  have nz : (j:ℤ)^2-(a:ℤ)*m^2 ≠ 0 := by
    intro e
    have f : (j:ℝ)^2 - (a:ℝ)*(m:ℝ)^2=0 := by exact_mod_cast e
    have h : (u-m)*(u+m)=0 := by
      apply mul_left_cancel₀ a0.ne'
      linear_combination f+eu
    rcases mul_eq_zero.mp h with h|h
    · exact ni.ne_int m (sub_eq_zero.mp h)
    exact ni.ne_int (-m) (by push_cast;linarith)
  have one : (1:ℝ) ≤ |(j:ℝ)^2 - (a:ℝ)*(m:ℝ)^2| := by
    exact_mod_cast (show (1:ℤ) ≤ |(j:ℤ)^2-(a:ℤ)*m^2| by exact Int.add_one_le_iff.mpr (abs_pos.mpr nz))
  rw [← eu,←mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_pos a0] at one
  change cut L ≤ |u-m|
  by_contra! bad
  unfold cut at bad
  have eps := (lt_div_iff₀ (by positivity : (0:ℝ)<12*L)).mp bad
  have thin : |u-m|<1 := by
    exact bad.trans_le ((div_le_iff₀ (by positivity : (0:ℝ)<12*L)).mpr (by linarith))
  have plus : |u+m| ≤ 4*(L:ℝ) := by
    rw [abs_le];constructor <;> linarith [(abs_lt.mp thin).1,(abs_lt.mp thin).2]
  have h := mul_le_mul al (mul_le_mul_of_nonneg_left plus (abs_nonneg (u-m)))
      (by positivity) (by norm_num)
  nlinarith

lemma minsep {x : ℝ} (hx : x=√2 ∨ x=√3) {L j : ℕ}
    (hj : 0<j) (jl : j≤L) (m : ℤ) :
    cut L ≤ |(j:ℝ)*(1/x) - (m:ℝ)| := by
  rcases hx with rfl|rfl
  · simpa using sep (a:=2) (.inl rfl)
      (by simpa using irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)) hj jl m
  simpa using sep (a:=3) (.inr rfl)
      (by simpa using irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)) hj jl m

lemma no_boundary {x : ℝ} (hx : x=√2 ∨ x=√3) {L j : ℕ}
    (hj : 0<j) (jl : j≤L) :
    cut L ≤ (j:ℝ)*(1/x)-⌊(j:ℝ)*(1/x)⌋ ∧
    cut L ≤ (⌊(j:ℝ)*(1/x)⌋:ℝ)+1-(j:ℝ)*(1/x) := by
  let u := (j:ℝ)*(1/x)
  have lo := minsep hx hj jl ⌊u⌋
  have hi := minsep hx hj jl (⌊u⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le u))] at lo
  rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one u)),neg_sub] at hi
  exact ⟨lo,hi⟩

lemma paired_floors {x : ℝ} (hx : x=√2 ∨ x=√3) {L j t : ℕ}
    (hj : 0<j) (jl : j≤L) {b : ℤ} (hb : |(t:ℝ)*(1/x)-b| < cut L) :
    ⌊((t:ℝ)+j)*(1/x)⌋ = ⌊(j:ℝ)*(1/x)⌋+b ∧
    ⌊((t:ℝ)-j)*(1/x)⌋ = -⌊(j:ℝ)*(1/x)⌋-1+b := by
  obtain ⟨lo,hi⟩ := no_boundary hx hj jl
  obtain ⟨a,c⟩ := abs_lt.mp hb
  constructor <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

lemma paired_letters {x : ℝ} (hx : x=√2 ∨ x=√3) {L t : ℕ}
    (ht : L < t) (sm : small x t (cut L)) {j : ℕ} (hj : 0<j) (jl : j<L) :
    (InBeatty x (t+j) ↔ InBeatty x j) ∧ (InBeatty x (t-1-j) ↔ InBeatty x j) := by
  obtain ⟨b,hb⟩ := sm
  have pos : 0<x := by rcases hx with rfl|rfl <;> positivity
  have irr : Irrational x := by
    rcases hx with rfl|rfl
    · exact irrational_sqrt_two
    simpa using irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
  obtain ⟨a,c⟩ := paired_floors hx hj jl.le hb
  obtain ⟨d,e⟩ := paired_floors hx (Nat.succ_pos j) jl hb
  simp only [event_iff pos irr]
  have f : ((t-1-j:ℕ):ℝ) = t-((j+1:ℕ):ℝ) := by
    rw [show t-1-j=t-(j+1) by omega,Nat.cast_sub (by omega)]
  have g : ((t-1-j:ℕ):ℝ)+1 = t-(j:ℝ) := by rw [f];push_cast;ring
  rw [g,f,Nat.cast_add,add_assoc]
  rw [Nat.cast_succ] at d e
  rw [Nat.cast_add,Nat.cast_one,a,c,d,e]
  omega


lemma cell (q : ℕ) (hq : 0<q) (u : ℝ) :
    0 ≤ ⌊q*Int.fract u⌋ ∧ ⌊q*Int.fract u⌋ < (q:ℤ) := by
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
  apply Int.floor_lt.mpr
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

def bin (q : ℕ) (hq : 0<q) (u : ℝ) : Fin q := ⟨⌊q*Int.fract u⌋.toNat,by
  have h := cell q hq u
  omega⟩

lemma same_bin {q : ℕ} {hq : 0<q} {u v : ℝ} (e : bin q hq u=bin q hq v) :
    |(u-v)-((⌊u⌋-⌊v⌋:ℤ):ℝ)|<1/(q:ℝ) := by
  have a := cell q hq u
  have b := cell q hq v
  have eq := congrArg Fin.val e
  change ⌊q*Int.fract u⌋.toNat=⌊q*Int.fract v⌋.toNat at eq
  have f : ⌊q*Int.fract u⌋=⌊q*Int.fract v⌋ := by omega
  have lo := Int.floor_le (q*Int.fract u)
  have hi := Int.lt_floor_add_one (q*Int.fract u)
  rw [f] at lo hi
  have l := Int.floor_le (q*Int.fract v)
  have h := Int.lt_floor_add_one (q*Int.fract v)
  rw [lt_div_iff₀ (by positivity : 0<(q:ℝ))]
  conv_lhs => arg 2; rw [←abs_of_pos (by positivity : 0<(q:ℝ))]
  rw [←abs_mul,abs_lt]
  push_cast
  unfold Int.fract at lo hi l h
  constructor <;> linarith

lemma joint_quadratic (L : ℕ) (pos : 0<L) :
    ∃ t : ℕ, L < t ∧ t ≤ (12*L)^2 ∧ joint t (cut L) := by
  let q := 12*L
  have h : 0<q := by unfold q;positivity
  let p (x : ℝ) (i : Fin (q^2+1)) := bin q h ((i.val:ℝ)*(1/x))
  let f (i) := (p (√2) i,p (√3) i)
  have n : Fintype.card (Fin q × Fin q) < Fintype.card (Fin (q^2+1)) := by
    simp [pow_two]
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f n
  have ord (i j : Fin (q^2+1)) (lt : i < j) (eq : f i=f j) :
      L < j.val-i.val ∧ j.val-i.val ≤ q^2 ∧ joint (j.val-i.val) (cut L) := by
    have small' (x : ℝ) (v : p x i=p x j) : small x (j.val-i.val) (cut L) := by
      have a := same_bin v.symm
      have eqd : cut L = 1/(q:ℝ) := by simp [cut,q]
      refine ⟨⌊(j.val:ℝ)*(1/x)⌋-⌊(i.val:ℝ)*(1/x)⌋,?_⟩
      rw [eqd,Nat.cast_sub (show i.val≤j.val from lt.le),sub_mul]
      exact a
    have s := small' (√2) (congrArg Prod.fst eq)
    refine ⟨?_,by omega,s,small' _ (congrArg Prod.snd eq)⟩
    obtain ⟨m,h⟩ := s
    exact lt_of_not_ge (fun le => h.not_ge (minsep (.inl rfl) (by omega) le m))
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨_,ord i j lt e⟩
  exact ⟨_,ord j i lt e.symm⟩


lemma forward_count {t L : ℕ}
    (e : ∀ j, 1 ≤ j → j < L → (hit (t+j) ↔ hit j)) :
    ∀ n : ℕ, 1 ≤ n → n≤L → C (t+n)+C 1=C (t+1)+C n := by
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro hn up
    by_cases z : n=0
    · subst n;rfl
    have f := e n (by omega) up
    rw [← Nat.add_assoc,step (t+n),step n,if_congr f rfl rfl]
    have := ih (by omega) (by omega)
    omega

lemma no_zero : ¬ hit 0 := by
  rintro ⟨⟨k,hk,h⟩,_⟩
  have a := (Nat.floor_eq_iff (by positivity : 0 ≤ (k:ℝ)*√2)).mp h.symm
  have r : 1 ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have l : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  norm_num at a
  nlinarith

theorem fold (L : ℕ) (pos : 0<L) :
    ∃ t : ℕ, L < t ∧ t≤(12*L)^2 ∧
      ∀ n : ℕ, 1≤n → n≤L →
        2*D n + D (t-n) ≤ D (t+n) ∧ D (t+n) ≤ 2*D n + D (t-n)+2 := by
  obtain ⟨t,lt,up,a,b⟩ := joint_quadratic L pos
  have letters (j : ℕ) (hj : 1≤j) (jl : j<L) :
      (hit (t+j) ↔ hit j) ∧ (hit (t-1-j) ↔ hit j) := by
    obtain ⟨f,g⟩ := paired_letters (.inl rfl) lt a hj jl
    obtain ⟨r,s⟩ := paired_letters (.inr rfl) lt b hj jl
    exact ⟨and_congr f r,and_congr g s⟩
  have z : C 1=0 := by rw [step 0,if_neg no_zero];rfl
  refine ⟨t,lt,up,fun n hn nl => ?_⟩
  have f := forward_count (fun j hj jl => (letters j hj jl).1) n hn nl
  have g := block_identity (show L-1<t by omega)
    (fun j hj jl => (letters j hj (by omega)).2) n hn (by omega)
  have e := step t
  have d := step (t-1)
  rw [Nat.sub_add_cancel (by omega)] at d
  have l : 2*C n + C (t-n) ≤ C (t+n) := by split_ifs at e d <;> omega
  have r : C (t+n) ≤ 2*C n + C (t-n)+2 := by split_ifs at e d <;> omega
  have l' : (2:ℝ)*C n + C (t-n) ≤ C (t+n) := by exact_mod_cast l
  have r' : (C (t+n):ℝ) ≤ 2*C n + C (t-n)+2 := by exact_mod_cast r
  unfold D
  rw [Nat.cast_add,Nat.cast_sub (by omega : n≤t)]
  constructor <;> linarith

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

set_option maxRecDepth 4096 in
/-- An abstract chain that grows by a factor of two while the indices
grow at most quadratically. The resulting estimate holds at every scale. -/
lemma chain (F : ℕ → ℝ)
    (d : ∀ n : ℕ, 0<n → ∃ m : ℕ, n < m ∧ m≤145*n^2 ∧ 2*F n ≤ F m)
    (n : ℕ) (pos : 0<n) (seed : 1 ≤ F n) :
    ∀ N : ℕ, n≤N → ∃ k : ℕ, n≤k ∧ k≤N ∧ N<145*k^2 ∧
       Real.log (145*k) ≤ Real.log (145*n) * F k := by
  intro N
  induction N with
  | zero => intros;omega
  | succ N ih =>
    intro le
    by_cases e : n=N+1
    · subst n
      have pp : 0 < Real.log (145*((N+1:ℕ):ℝ)) := by
        apply Real.log_pos
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) N]
      refine ⟨N+1,le_rfl,le_rfl,by nlinarith,?_⟩
      exact le_mul_of_one_le_right pp.le seed
    obtain ⟨k,nk,kn,up,c⟩ := ih (by omega)
    by_cases z : N+1<145*k^2
    · exact ⟨k,nk,by omega,z,c⟩
    obtain ⟨m,km,b,h⟩ := d k (by omega)
    have l : 0 < m := by omega
    refine ⟨m,by omega,by omega,?_,?_⟩
    · have : k^2 < m^2 := Nat.pow_lt_pow_left km (by decide)
      omega
    have bp : 0 < Real.log (145*(n:ℝ)) := by
      apply Real.log_pos
      have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
      linarith
    have step : 145*(m:ℝ) ≤ (145*(k:ℝ))^2 := by
      have b' : (m:ℝ) ≤ 145*(k:ℝ)^2 := by exact_mod_cast b
      nlinarith
    calc
      _ ≤ Real.log ((145*(k:ℝ))^2) := Real.log_le_log (by positivity) step
      _ = 2 * Real.log (145*(k:ℝ)) := by rw [Real.log_pow];norm_num
      _ ≤ Real.log (145*(n:ℝ)) * F m := by
        linarith [mul_le_mul_of_nonneg_left h bp.le]

lemma log_everywhere (F : ℕ → ℝ)
    (d : ∀ n : ℕ, 0<n → ∃ m : ℕ, n < m ∧ m≤145*n^2 ∧ 2*F n ≤ F m)
    (n : ℕ) (pos : 0<n) (seed : 1 ≤ F n) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, n≤N → ∃ k : ℕ, n≤k ∧ k≤N ∧ c*Real.log N < F k := by
  have p : 0 < Real.log (145*(n:ℝ)) := by
    apply Real.log_pos
    have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    linarith
  refine ⟨1/(2*Real.log (145*(n:ℝ))),by positivity,fun N l => ?_⟩
  obtain ⟨k,low,up,b,q⟩ := chain F d n pos seed N l
  have z : 0<N := by omega
  have a : (N:ℝ)<(145*(k:ℝ))^2 := by
    have b' : (N:ℝ) < 145*(k:ℝ)^2 := by exact_mod_cast b
    nlinarith
  have e := Real.log_lt_log (by positivity) a
  rw [Real.log_pow] at e
  norm_num at e
  refine ⟨k,low,up,?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

lemma grow_pos {B : ℝ} (low : ∀ n, -B≤D n) (n : ℕ) (hn : 0<n) :
    ∃ m : ℕ, n < m ∧ m≤145*n^2 ∧ 2*(D n-B) ≤ D m-B := by
  obtain ⟨t,lt,sz,e⟩ := fold n hn
  have h := (e n hn le_rfl).1
  exact ⟨t+n,by omega,by nlinarith,by linarith [low (t-n)]⟩

lemma grow_neg {B : ℝ} (high : ∀ n, D n≤B) (n : ℕ) (hn : 0<n) :
    ∃ m : ℕ, n < m ∧ m≤145*n^2 ∧ 2*(-D n-B-2) ≤ -D m-B-2 := by
  obtain ⟨t,lt,sz,e⟩ := fold n hn
  have h := (e n hn le_rfl).2
  exact ⟨t+n,by omega,by nlinarith,by linarith [high (t-n)]⟩

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset Filter
open scoped Classical Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a346308.R2.H1.lean#L494-L598
-- Credit: @mjkang-estrella, for the biquadratic unit and the three shrinking conjugates.
-- The unit supplies returns with a nonintegral drift, ruling out bounded discrepancy.
lemma estimates :
    (1.4142:ℝ) < √2 ∧ √2 < 1.4143 ∧ (1.7320:ℝ) < √3 ∧ √3 < 1.7321 ∧
    (2.4494:ℝ) < √6 ∧ √6 < 2.4495 := by
  have h₂ := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₆ := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have h₂' := sqrt_nonneg (2:ℝ)
  have h₃' := sqrt_nonneg (3:ℝ)
  have h₆' := sqrt_nonneg (6:ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma moved {x y : ℝ} (hx : x=√2 ∨ x= -√2) (hy : y=√3 ∨ y= -√3)
    (neg : x<0 ∨ y<0) :
    |59+42*x+34*y+24*(x*y)| ≤ 3/4 := by
  obtain ⟨a,b,c,d,e,f⟩ := estimates
  have s : √2 * √3 = (√6 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [neg_mul,mul_neg,neg_neg,s,abs_le] <;>
    rcases neg with h|h <;> constructor <;> linarith

set_option maxHeartbeats 600000 in
lemma shrink (n : ℕ) : ∃ a b c d : ℕ, ∀ x y : ℝ,
    (x=√2 ∨ x= -√2) → (y=√3 ∨ y= -√3) → (x<0 ∨ y<0) →
    |a + b*x + c*y + (d+1/2)*(x*y)| ≤ 2*(3/4)^n := by
  induction n with
  | zero =>
    refine ⟨0,0,0,0,fun x y hx hy _ => ?_⟩
    have s : √2 * √3 = (√6 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    obtain ⟨_,_,_,_,e,f⟩ := estimates
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp only [Nat.cast_zero,zero_mul,zero_add,neg_mul,mul_neg,neg_neg,s,pow_zero,mul_one,abs_le] <;>
      constructor <;> linarith
  | succ n ih =>
    obtain ⟨a,b,c,d,E⟩ := ih
    refine ⟨59*a+84*b+102*c+144*d+72,42*a+59*b+72*c+102*d+51,
      34*a+48*b+59*c+84*d+42,24*a+34*b+42*c+59*d+29,fun x y hx hy neg => ?_⟩
    have x2 : x^2=2 := by rcases hx with rfl|rfl <;> norm_num
    have y2 : y^2=3 := by rcases hy with rfl|rfl <;> norm_num
    specialize E x y hx hy neg
    have e := mul_le_mul (moved hx hy neg) E (abs_nonneg _) (by norm_num)
    have eq :
        ((59*a+84*b+102*c+144*d+72:ℕ):ℝ)+((42*a+59*b+72*c+102*d+51:ℕ):ℝ)*x+
        ((34*a+48*b+59*c+84*d+42:ℕ):ℝ)*y+
        (((24*a+34*b+42*c+59*d+29:ℕ):ℝ)+1/2)*(x*y) =
        (59+42*x+34*y+24*(x*y))*(a+b*x+c*y+(d+1/2)*(x*y)) := by
      push_cast
      linear_combination
        -(42*b+24*b*y+42*(d+1/2:ℝ)*y+24*(d+1/2:ℝ)*y^2)*x2
        - (34*c+24*c*x+34*(d+1/2:ℝ)*x+48*(d+1/2:ℝ))*y2
    rw [eq,abs_mul,pow_succ]
    linarith

lemma gauss_shift (δ : ℝ) (hd : 0<δ) :
    ∃ t : ℕ, joint t δ ∧ ∀ b : ℤ, 1/4 ≤ |(t:ℝ)*(1/√6)-b| := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds
    (show (0:ℝ) < min δ (1/4) / 2 by positivity))).exists
  change (3/4:ℝ)^n < min δ (1/4) / 2 at hn
  obtain ⟨small',tiny⟩ := lt_min_iff.mp (show 2*(3/4:ℝ)^n < min δ (1/4) by linarith)
  obtain ⟨a,b,c,d,h⟩ := shrink n
  obtain ⟨a2,_,a3,_,a6,_⟩ := estimates
  have h1 := h (-√2) (√3) (.inr rfl) (.inl rfl) (.inl (by linarith))
  have h2 := h (√2) (-√3) (.inl rfl) (.inr rfl) (.inr (by linarith))
  have h3 := h (-√2) (-√3) (.inr rfl) (.inr rfl) (.inl (by linarith))
  have s : √2 * √3 = (√6 : ℝ) := by rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)];norm_num
  simp only [neg_mul,mul_neg,neg_neg,s,abs_le] at h1 h2 h3
  have div (x y : ℝ) (hx : 1 ≤ x) (h : |a-y*x| ≤ 2*(3/4:ℝ)^n) :
      |a*(1/x)-y| ≤ 2*(3/4:ℝ)^n := by
    have pos : 0<x := by linarith
    rw [show (a:ℝ)*(1/x)-y=((a:ℝ)-y*x)/x by field_simp,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact h.trans (le_mul_of_one_le_right (by positivity) hx)
  have e2 := div (√2) b (by linarith) (abs_le.mpr (by constructor <;> linarith))
  have e3 := div (√3) c (by linarith) (abs_le.mpr (by constructor <;> linarith))
  have e6 := div (√6) (d+1/2) (by linarith) (abs_le.mpr (by constructor <;> linarith))
  refine ⟨a,⟨⟨b,by rw [Int.cast_natCast];exact e2.trans_lt small'⟩,
    ⟨c,by rw [Int.cast_natCast];exact e3.trans_lt small'⟩⟩,fun k => ?_⟩
  obtain ⟨u,v⟩ := abs_lt.mp (e6.trans_lt tiny)
  rcases le_or_gt k d with hk|hk
  · have x : (k:ℝ)≤d := by exact_mod_cast hk
    exact le_trans (by linarith) (le_abs_self _)
  have x : (d:ℝ)+1≤k := by exact_mod_cast (show (d:ℤ)+1≤k by omega)
  exact le_trans (by linarith) (neg_le_abs _)

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

theorem translated (L : ℕ) (pos : 0<L) :
    ∃ t : ℕ, L < t ∧ ∃ a : ℝ, 1/4 ≤ |a| ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ L → D (t+n)=D n+a := by
  obtain ⟨t,⟨a,b⟩,h⟩ := gauss_shift (cut L) (by unfold cut;positivity)
  have tpos : 0<t := Nat.pos_of_ne_zero (by
    intro e
    subst t
    have := h 0
    norm_num at this)
  have ht : L < t := by
    obtain ⟨k,z⟩ := a
    exact lt_of_not_ge (fun e => z.not_ge (minsep (.inl rfl) tpos e k))
  have letters (j : ℕ) (hj : 1≤j) (jl : j<L) : hit (t+j) ↔ hit j :=
    and_congr (paired_letters (.inl rfl) ht a hj jl).1 (paired_letters (.inr rfl) ht b hj jl).1
  refine ⟨t,ht,D (t+1)-D 1,?_,?_⟩
  · have e := h ((C (t+1):ℤ)-C 1)
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_sub_comm] at e
    unfold D
    rw [Nat.cast_add,Nat.cast_one]
    convert e using 2
    ring
  intro n hn nl
  have e : (C (t+n):ℝ) + C 1=C (t+1) + (C n:ℝ) := by
    exact_mod_cast forward_count letters n hn nl
  unfold D
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith

/-- Translate both extrema by the same amount. At least one side expands. -/
theorem wide (B : ℝ) : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ B < D i-D j := by
  have bigger (n : ℕ) : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ (n:ℝ)/4 ≤ D i-D j := by
    induction n with
    | zero => exact ⟨1,1,one_pos,one_pos,by simp⟩
    | succ n ih =>
      obtain ⟨i,j,ip,jp,e⟩ := ih
      obtain ⟨t,_,a,ha,shift⟩ := translated (max i j) (ip.trans_le (le_max_left _ _))
      rw [Nat.cast_succ]
      rcases le_abs.mp ha with hp|hn
      · exact ⟨t+i,j,by omega,jp,by rw [shift i ip (le_max_left _ _)];linarith⟩
      exact ⟨i,t+j,ip,by omega,by rw [shift j jp (le_max_right _ _)];linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (4*B)
  obtain ⟨i,j,ip,jp,e⟩ := bigger n
  exact ⟨i,j,ip,jp,by linarith⟩

theorem high_if_low {B : ℝ} (low : ∀ i, -B ≤ D i) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ B + c*log N < D i := by
  obtain ⟨i,j,ip,_,e⟩ := wide (2*B+1)
  obtain ⟨c,pos,q⟩ := log_everywhere (fun n => D n-B) (grow_pos low) i ip
    (by linarith [low j])
  exact ⟨c,pos,i,fun N n => by
    obtain ⟨k,z,l,h⟩ := q N n
    exact ⟨k,by omega,l,by linarith⟩⟩

theorem low_if_high {B : ℝ} (high : ∀ i, D i ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ B+2+c*log N < -D i := by
  obtain ⟨i,j,_,jp,e⟩ := wide (2*B+3)
  obtain ⟨c,pos,q⟩ := log_everywhere (fun n => -D n-B-2) (grow_neg high) j jp
    (by linarith [high i])
  exact ⟨c,pos,j,fun N n => by
    obtain ⟨k,z,l,h⟩ := q N n
    exact ⟨k,by omega,l,by linarith⟩⟩

theorem counterexample_growth (e : ¬(∀ B : ℝ, (∃ i, D i < -B) ∧ ∃ j, B < D j)) :
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ c*log N < sign*D i := by
  push Not at e
  obtain ⟨B,b⟩ := e
  by_cases low : ∀ i, -B ≤ D i
  · obtain ⟨c,pos,m,p⟩ := high_if_low low
    have z := low 0
    simp [D,C] at z
    refine ⟨1,.inl rfl,c,pos,m,fun N l => ?_⟩
    obtain ⟨i,a,d,f⟩ := p N l
    exact ⟨i,a,d,by linarith⟩
  push Not at low
  have high : ∀ i, D i≤B := b low
  obtain ⟨c,pos,m,p⟩ := low_if_high high
  have z := high 0
  simp [D,C] at z
  refine ⟨-1,.inr rfl,c,pos,m,fun N l => ?_⟩
  obtain ⟨i,a,d,f⟩ := p N l
  exact ⟨i,a,d,by linarith⟩

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

def compactReturns : Prop := ∃ K : ℝ, ∀ L : ℕ, 0<L →
  ∃ t : ℕ, L < t ∧ joint t (cut L) ∧ |D (t-1)|≤K

lemma cut_small {i j : ℕ} (hi : 0 < i) (h : i≤j) : cut j ≤ cut i := by
  unfold cut
  have a : (i:ℝ) ≤ j := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma shift_sub {x d e a : ℝ} {i j : ℕ}
    (hi : small x i d) (hj : small x j e) (le : i≤j) (de : d+e≤a) :
    small x (j-i) a := by
  obtain ⟨b,u⟩ := hi
  obtain ⟨c,v⟩ := hj
  refine ⟨c-b,?_⟩
  rw [Nat.cast_sub le,Int.cast_sub,abs_lt]
  constructor <;> linarith [(abs_lt.mp u).1,(abs_lt.mp u).2,(abs_lt.mp v).1,(abs_lt.mp v).2]

lemma refine_return (h : compactReturns) (L : ℕ) (p : 1≤L) :
    ∃ s : ℕ, L < s ∧ joint s (cut L) ∧ |D (s+1)-D 1|<1/100 := by
  obtain ⟨K,g⟩ := h
  choose! f rule using g
  let q : ℕ → ℕ := Nat.rec 0 fun _ z => f (z+2*L)
  have step (i : ℕ) : q i + 2*L < q (i+1) ∧ joint (q (i+1)) (cut (q i+2*L)) ∧
      |D (q (i+1)-1)| ≤ K := rule (q i+2*L) (by omega)
  have mono : StrictMono q := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (step i).1
  let bin (i : ℕ) := ⌊100 * D (q (i+1)-1)⌋
  let T := Icc ⌊-100*K⌋ ⌊100*K⌋
  have bound (i : ℕ) : bin i ∈ T := mem_Icc.mpr
    ⟨Int.floor_mono (by linarith [(abs_le.mp (step i).2.2).1]),
     Int.floor_mono (by linarith [(abs_le.mp (step i).2.2).2])⟩
  have overlap : ∃ i j : ℕ, i < j ∧ bin i=bin j := by
    by_contra! no
    have inj : Function.Injective bin := fun i j eq => by
      rcases lt_trichotomy i j with a|a|a
      · exact (no i j a eq).elim
      · exact a
      exact (no j i a eq.symm).elim
    have sz := card_le_card (show (range (T.card+1)).image bin ⊆ T by
      exact image_subset_iff.mpr fun n _ => bound n)
    rw [card_image_of_injective _ inj,card_range] at sz
    omega
  obtain ⟨i,j,ij,e⟩ := overlap
  have di := Int.lt_floor_add_one (100*D (q (i+1)-1))
  have fi := Int.floor_le (100*D (q (i+1)-1))
  have dj := Int.lt_floor_add_one (100*D (q (j+1)-1))
  have fj := Int.floor_le (100*D (q (j+1)-1))
  unfold bin at e
  rw [e] at di fi
  have cl : |D (q (j+1)-1)-D (q (i+1)-1)|<1/100 := by rw [abs_lt];constructor <;> linarith
  have before := mono.monotone (show i+1 ≤ j from ij)
  have a := (step i).1
  have b := (step j).1
  have cutBound : cut (q i+2*L)+cut (q j+2*L) ≤ cut L := by
    have m := cut_small (i:=2*L) (j:=q i+2*L) (by omega) (by omega)
    have n := cut_small (i:=2*L) (j:=q j+2*L) (by omega) (by omega)
    refine (add_le_add m n).trans (le_of_eq ?_)
    unfold cut
    push_cast
    have lp : (L:ℝ)≠0 := by exact_mod_cast (show L≠0 by omega)
    field_simp
    ring
  have ja := (step j).2.1
  refine ⟨q (j+1)-q (i+1),by omega,⟨shift_sub (step i).2.1.1 ja.1 (by omega) cutBound,
    shift_sub (step i).2.1.2 ja.2 (by omega) cutBound⟩,?_⟩
  have z := block_identity (t:=q (j+1)) (L:=q j+2*L-1) (by omega) (by
    intro k hk up
    exact and_congr (paired_letters (.inl rfl) b ja.1 hk (by omega)).2
      (paired_letters (.inr rfl) b ja.2 hk (by omega)).2)
    (q (i+1)-1) (by omega) (by omega)
  rw [show q (j+1)-(q (i+1)-1)=q (j+1)-q (i+1)+1 by omega] at z
  have eq := congrArg Nat.cast (α:=ℕ) (β:=ℝ) z
  rw [Nat.cast_add,Nat.cast_add] at eq
  convert cl using 2
  unfold D
  rw [Nat.cast_add,Nat.cast_sub (by omega : q (i+1)≤q (j+1)),
    Nat.cast_sub (by omega : 1≤q (i+1)),Nat.cast_sub (by omega : 1≤q (j+1)),Nat.cast_one]
  linarith

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

def soft (s : ℝ) : Prop := ∀ ε : ℝ, 0<ε → ∀ N : ℕ,
  ∃ L : ℕ, N < L ∧ ∃ t : ℕ, L < t ∧ joint t (cut L) ∧ s*D (t-1) ≤ ε*log L

theorem threshold_signs (p : soft 1) (m : soft (-1)) (B : ℝ) :
    (∃ n, D n < -B) ∧ ∃ n, B < D n := by
  have f : ∀ L t : ℕ, L < t → joint t (cut L) → ∀ n : ℕ, 1≤n → n≤L →
      D (t-n)+D n = D (t-1)+D 1 := by
    rintro L t ht ⟨a,b⟩ n hn nl
    have e := block_identity (t:=t) (L:=L-1) (by omega) (by
      intro j hj up
      exact and_congr (paired_letters (.inl rfl) ht a hj (by omega)).2
        (paired_letters (.inr rfl) ht b hj (by omega)).2)
      n hn (by omega)
    have r := congrArg Nat.cast (α:=ℕ) (β:=ℝ) e
    rw [Nat.cast_add,Nat.cast_add] at r
    unfold D
    rw [Nat.cast_sub (by omega : n≤t),Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
    linarith
  have z : -1 ≤ D 1 ∧ D 1 ≤ 0 := by
    have e : C 1=0 := by rw [step 0,if_neg no_zero];rfl
    have s : 1 < √6 := by nlinarith [sqrt_nonneg 6,sq_sqrt (by norm_num : (0:ℝ)≤6)]
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) s.le
    have x : 0 < 1/√6 := by positivity
    unfold D
    rw [e,Nat.cast_zero,Nat.cast_one]
    constructor <;> linarith
  constructor
  · by_contra! h
    obtain ⟨c,hc,N,big⟩ := high_if_low h
    obtain ⟨L,hL,t,lt,q,d⟩ := p c hc N
    obtain ⟨i,hi,il,a⟩ := big L hL.le
    linarith [f L t lt q i hi il,h (t-i)]
  by_contra! h
  obtain ⟨c,hc,N,big⟩ := low_if_high h
  obtain ⟨L,hL,t,lt,q,d⟩ := m c hc N
  obtain ⟨i,hi,il,a⟩ := big L hL.le
  linarith [f L t lt q i hi il,h (t-i)]

/-- For fixed precision, every sufficiently long interval contains a return. -/
theorem dense_returns (L : ℕ) (pl : 0<L) :
    ∃ R : ℕ, ∀ n : ℕ, R ≤ n → ∃ t : ℕ, t≤n ∧ n≤t+R ∧ joint t (cut L) := by
  let q := 12*L
  have h : 0<q := by unfold q;positivity
  let p (x : ℝ) (n : ℕ) := bin q h ((n:ℝ)*(1/x))
  let f (i) := (p (√2) i,p (√3) i)
  have rep (z : Fin q × Fin q) : ∃ k : ℕ, (∃ n, f n=z) → f k=z := by
    by_cases e : ∃ n, f n=z
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun w => (e w).elim⟩
  choose k rule using rep
  let R := univ.sup k
  refine ⟨R,fun n hn => ?_⟩
  let m := k (f n)
  have lm : m≤R := Finset.le_sup (s:=univ) (f:=k) (mem_univ _)
  have eq : f m=f n := rule (f n) ⟨n,rfl⟩
  have r (x : ℝ) (a : p x m=p x n) : small x (n-m) (cut L) := by
    have b := same_bin a.symm
    have eqd : cut L=1/(q:ℝ) := by simp [cut,q]
    refine ⟨⌊(n:ℝ)*(1/x)⌋-⌊(m:ℝ)*(1/x)⌋,?_⟩
    rw [eqd,Nat.cast_sub (by omega : m≤n),sub_mul]
    exact b
  exact ⟨n-m,by omega,by omega,r _ (congrArg Prod.fst eq),r _ (congrArg Prod.snd eq)⟩

theorem error_lipschitz {i j : ℕ} (a : i ≤ j) :
    |D j-D i| ≤ (j:ℝ)-i := by
  have c : C i ≤ C j ∧ C j-C i ≤ j-i := by
    induction j with
    | zero =>
      have e : i=0 := by omega
      subst i;simp
    | succ j ih =>
      by_cases e : i=j+1
      · subst i;simp
      specialize ih (by omega)
      rw [step]
      split <;> omega
  have c' : (C i : ℝ)≤C j := by exact_mod_cast c.1
  have c'' : (C j:ℝ)+i ≤ j+(C i:ℝ) := by exact_mod_cast (show C j + i ≤ j + C i by omega)
  have s : 1 < √6 := by nlinarith [sqrt_nonneg 6,sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) s.le
  have x : 0 < 1/√6 := by positivity
  have y : (i:ℝ)≤j := by exact_mod_cast a
  have g : 1/√6 ≤ 1 := by linarith
  unfold D
  rw [abs_le]
  constructor <;> nlinarith

theorem necessary (z : ∀ B : ℝ, (∃ n, D n < -B) ∧ ∃ n, B < D n) :
    soft 1 ∧ soft (-1) := by
  have aux (N : ℕ) :
      ∃ L : ℕ, N < L ∧ (∃ t : ℕ, L < t ∧ joint t (cut L) ∧ D (t-1)≤0) ∧
        (∃ t : ℕ, L < t ∧ joint t (cut L) ∧ 0 ≤ D (t-1)) := by
    let L := N+1
    obtain ⟨R,r⟩ := dense_returns L (by unfold L;omega)
    let b := R+L+2
    have shift (n : ℕ) (large : (b:ℝ) < |D n|) :
        ∃ t : ℕ, L < t ∧ joint t (cut L) ∧ |D n-D (t-1)| ≤ b := by
      have a := error_lipschitz (Nat.zero_le n)
      have e : D 0=0 := by simp [D,C]
      rw [e,sub_zero,Nat.cast_zero,sub_zero] at a
      have bn : b < n := by exact_mod_cast (large.trans_le a)
      unfold b at bn
      obtain ⟨t,tn,nt,h⟩ := r n (by omega)
      refine ⟨t,by omega,h,(error_lipschitz (by omega : t-1≤n)).trans ?_⟩
      have bound : (n:ℝ) ≤ (b:ℝ)+((t-1:ℕ):ℝ) := by exact_mod_cast (show n ≤ b+(t-1) by unfold b;omega)
      linarith
    obtain ⟨⟨i,di⟩,⟨j,dj⟩⟩ := z b
    obtain ⟨t,a,b₁,c⟩ := shift i (by linarith [neg_le_abs (D i)])
    obtain ⟨u,d,e,f⟩ := shift j (by linarith [le_abs_self (D j)])
    exact ⟨L,by unfold L;omega,⟨t,a,b₁,by linarith [(abs_le.mp c).1]⟩,
      ⟨u,d,e,by linarith [(abs_le.mp f).2]⟩⟩
  constructor
  · intro ε pe N
    obtain ⟨L,l,⟨t,e,h,d⟩,_⟩ := aux N
    have m : 0 ≤ log L := log_nonneg (by exact_mod_cast (show 1≤L by omega))
    exact ⟨L,l,t,e,h,by linarith [mul_nonneg pe.le m]⟩
  intro ε pe N
  obtain ⟨L,l,_,⟨t,e,h,d⟩⟩ := aux N
  have m : 0 ≤ log L := log_nonneg (by exact_mod_cast (show 1≤L by omega))
  exact ⟨L,l,t,e,h,by linarith [mul_nonneg pe.le m]⟩

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

def special (m : ℕ) :=
  Nat.sqrt (m^2/2)<Nat.sqrt ((m+1)^2/2) ∧ Nat.sqrt (m^2/3)<Nat.sqrt ((m+1)^2/3)

lemma floorNat (a : ℕ) (ha : 0 < a) (m : ℕ) :
    ⌊(m:ℝ) * (1/√a)⌋ = (Nat.sqrt (m^2/a):ℤ) := by
  let n := Nat.sqrt (m^2/a)
  have p : 0 < (a:ℝ) := by exact_mod_cast ha
  have q : 0 < √(a:ℝ) := by positivity
  have s := sq_sqrt p.le
  have low : (n:ℝ)^2*a ≤ (m:ℝ)^2 := by
    exact_mod_cast ((Nat.le_div_iff_mul_le ha).mp (Nat.sqrt_le' (m^2/a)))
  have high : (m:ℝ)^2 < ((n:ℝ)+1)^2*a := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt' (m^2/a)))
  change _ = (n:ℤ)
  rw [Int.floor_eq_iff,←div_eq_mul_one_div,le_div_iff₀ q,div_lt_iff₀ q]
  push_cast
  rw [←s,←mul_pow] at low high
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) m,
    show 0 ≤ (n:ℝ) * √a by positivity]

lemma special_iff (m : ℕ) : hit m ↔ special m := by
  have i3 : Irrational (√3) := by
    simpa using irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (3:ℕ) by decide +kernel)
  have a (n : ℕ) : ⌊(n:ℝ)*(1/√2)⌋=(Nat.sqrt (n^2/2):ℤ) := by simpa using floorNat 2 (by decide) n
  have b (n : ℕ) : ⌊(n:ℝ)*(1/√3)⌋=(Nat.sqrt (n^2/3):ℤ) := by simpa using floorNat 3 (by decide) n
  rw [hit,event_iff (by positivity) irrational_sqrt_two,event_iff (by positivity) i3]
  have e : (m:ℝ)+1=((m+1:ℕ):ℝ) := by push_cast;rfl
  rw [e,a,a,b,b]
  unfold special
  omega

lemma witness : C 46=18 ∧ hit 46 := by
  let Q (n : ℕ) := Nat.sqrt (n^2/2)<Nat.sqrt ((n+1)^2/2) ∧
    Nat.sqrt (n^2/3)<Nat.sqrt ((n+1)^2/3)
  have cast : ∀ n, C n=Nat.count Q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step,Nat.count_succ,ih]
      by_cases h : hit n
      · rw [if_pos h,if_pos (show Q n from (special_iff n).mp h)]
      rw [if_neg h,if_neg (show ¬Q n from mt (special_iff n).mpr h)]
  have good : Nat.count Q 46=18 ∧ Q 46 := by
    unfold Q
    decide +kernel
  exact ⟨(cast _).trans good.1,(special_iff _).mpr good.2⟩

lemma infinite_zero (h : compactReturns) :
    {n : ℕ | 0 < n ∧ d n=0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨s,large,⟨a,b⟩,close⟩ := refine_return h (3*N+47) (by omega)
  have hs := (show 3*N+47 < s from large)
  have e (j : ℕ) (hj : 1 ≤ j) (up : j<3*N+47) : hit (s+j) ↔ hit j :=
    and_congr (paired_letters (.inl rfl) hs a hj up).1 (paired_letters (.inr rfl) hs b hj up).1
  have good := (e 46 (by decide) (by omega)).mpr witness.2
  have bnd := forward_count e 46 (by decide) (by omega)
  have z : C 1=0 := by rw [step 0,if_neg no_zero];rfl
  rw [z,add_zero,witness.1] at bnd
  let k := C (s+46)+1
  have eq : BeattyData.a k = s+46 := by
    unfold BeattyData.a k
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count good
  have hk : (k:ℝ)=(C (s+1):ℝ)+19 := by unfold k;rw [bnd];push_cast;ring
  unfold D at close
  rw [Nat.cast_add,Nat.cast_one,z,Nat.cast_zero] at close
  have small : |(C (s+1):ℝ)-s*(1/√6)|<1/100 := by
    convert close using 2
    ring
  obtain ⟨a',b'⟩ := abs_lt.mp small
  have p : 0 < √6 := by positivity
  have l := (lt_div_iff₀ p).mp (show (C (s+1):ℝ)-1/100 < s/√6 by rw [div_eq_mul_one_div (s:ℝ)];linarith)
  have u := (div_lt_iff₀ p).mp (show (s:ℝ)/√6 < (C (s+1):ℝ)+1/100 by rw [div_eq_mul_one_div (s:ℝ)];linarith)
  obtain ⟨_,_,_,_,r,t⟩ := estimates
  have f : ⌊(k:ℝ)*√6⌋ = ((s+46:ℕ):ℤ) := by
    rw [hk,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨k,⟨Nat.succ_pos _,by unfold d;rw [eq,f,sub_self]⟩,?_⟩
  have y := Int.floor_le ((k:ℝ)*√6)
  rw [f] at y
  push_cast at y
  have y' : (s:ℝ)+46 < 3*k := by nlinarith [show 0 < (k:ℝ) by exact_mod_cast Nat.succ_pos _]
  have y'' : s+46 < 3*k := by exact_mod_cast y'
  omega

end BeattyReturn
end

noncomputable section
namespace BeattyReturn
open BeattyData Real Finset
open scoped Classical

lemma soft_of_compact (h : compactReturns) : soft 1 ∧ soft (-1) := by
  obtain ⟨K,f⟩ := h
  have choice (ε : ℝ) (p : 0 < ε) (N : ℕ) :
      ∃ L : ℕ, N < L ∧ ∃ t : ℕ, L < t ∧ joint t (cut L) ∧ |D (t-1)| ≤ ε*log L := by
    obtain ⟨L,hL⟩ := exists_nat_gt (max (N:ℝ) (exp (K/ε)))
    obtain ⟨a,b⟩ := max_lt_iff.mp hL
    have n : N < L := by exact_mod_cast a
    have lp : 0 < (L:ℝ) := (exp_pos _).trans b
    have low : K/ε < log L := (Real.lt_log_iff_exp_lt lp).mpr b
    obtain ⟨t,ht,r,e⟩ := f L (by omega)
    exact ⟨L,n,t,ht,r,e.trans (by linarith [(div_lt_iff₀ p).mp low])⟩
  constructor
  · intro ε p N
    obtain ⟨L,l,t,u,r,e⟩ := choice ε p N
    exact ⟨L,l,t,u,r,by rw [one_mul];exact (le_abs_self _).trans e⟩
  intro ε p N
  obtain ⟨L,l,t,u,r,e⟩ := choice ε p N
  exact ⟨L,l,t,u,r,by rw [neg_one_mul];exact (neg_le_abs _).trans e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a346308.R2.lean#L71-L161
-- Credit: @damred for the monotone rank transfer.
set_option maxHeartbeats 1100000 in
theorem compact_solution (h : compactReturns) :
    (∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ d n < B) ∧ (∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ B < d n) ∧
      {n : ℕ | 0 < n ∧ d n = 0}.Infinite := by
  obtain ⟨p,m⟩ := soft_of_compact h
  have signs := threshold_signs p m
  let hit (m : ℕ) := InBeatty (√2) m ∧ InBeatty (√3) m
  let cnt := Nat.count hit
  let γ := 1/√6
  let gap := fun n : ℕ => (cnt n:ℝ) - n*γ
  have irr6 : Irrational (√6) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (6 : ℕ) by decide +kernel))
  have a_eq (j : ℕ) : a (j+1) = Nat.nth hit j := by
    unfold a
    rw [Nat.add_sub_cancel]
  change ∀ B : ℝ, (∃ n, gap n < -B) ∧ ∃ n, B < gap n at signs
  have gamma_pos : 0 < γ := by unfold γ; positivity
  have sq6_gt : 2 < √6 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (6:ℝ) by norm_num),
      Real.sqrt_nonneg 6]

  have hit_infinite : (Set.ofPred hit).Infinite := by
    intro hf
    obtain ⟨n,hn⟩ := (signs hf.toFinset.card).2
    have hu : cnt n ≤ hf.toFinset.card := Nat.count_le_card hf n
    unfold gap at hn
    linarith [show (cnt n:ℝ) ≤ hf.toFinset.card by exact_mod_cast hu,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) gamma_pos.le]

  have unbounded_below (B : ℤ) : ∃ n : ℕ, 0 < n ∧ d n < B := by
    obtain ⟨n,hn⟩ := (signs (|(B:ℝ)|+2)).2
    unfold gap γ at hn
    have h₁ : 0 < cnt n := by
      have : 0 < (cnt n:ℝ) := by
        linarith [abs_nonneg (B:ℝ),
        show 0 ≤ (n:ℝ)*(1/√6) by positivity]
      exact_mod_cast this
    let j := cnt n - 1
    have e : cnt n = j+1 := by omega
    have hx : a (cnt n) < n := by
      rw [e,a_eq]
      exact Nat.nth_lt_of_lt_count (show j < cnt n by omega)
    have hy : |(B:ℝ)|+2+(n:ℝ)/√6 < cnt n := by rw [div_eq_mul_one_div]; linarith
    have hz := (div_lt_iff₀ (by positivity : 0 < √6)).mp
      (show (n:ℝ)/√6 < cnt n - (|(B:ℝ)|+2) by linarith)
    refine ⟨cnt n,h₁,?_⟩
    unfold d
    have ha : (a (cnt n):ℤ) - B < ⌊(cnt n:ℝ)*√6⌋ := by
      have ht := Int.lt_floor_add_one ((cnt n:ℝ)*√6)
      have t : (a (cnt n):ℝ) - B < (⌊(cnt n:ℝ)*√6⌋:ℝ) := by
        have u : (a (cnt n):ℝ) < n := by exact_mod_cast hx
        nlinarith [neg_le_abs (B:ℝ),abs_nonneg (B:ℝ),sq6_gt]
      exact_mod_cast t
    omega

  have unbounded_above (B : ℤ) : ∃ n : ℕ, 0 < n ∧ B < d n := by
    obtain ⟨n,hn⟩ := (signs (|(B:ℝ)|+2)).1
    unfold gap γ at hn
    have hx : n ≤ a (cnt n+1) := by
      rw [a_eq]
      exact Nat.le_nth_count (hit_infinite) n
    have hy : (cnt n:ℝ) + (|(B:ℝ)|+2) < (n:ℝ)/√6 := by rw [div_eq_mul_one_div]; linarith
    have hz := (lt_div_iff₀ (by positivity : 0 < √6)).mp hy
    refine ⟨cnt n+1,by omega,?_⟩
    unfold d
    have t : (B:ℝ) + (⌊((cnt n+1 : ℕ):ℝ)*√6⌋:ℝ) < a (cnt n+1) := by
      have ht := Int.floor_le (((cnt n+1:ℕ):ℝ)*√6)
      have u : (n:ℝ) ≤ a (cnt n +1) := by exact_mod_cast hx
      push_cast at ht ⊢
      nlinarith [le_abs_self (B:ℝ),abs_nonneg (B:ℝ),sq6_gt]
    exact lt_sub_iff_add_lt.mpr (by exact_mod_cast t)
  exact ⟨unbounded_below,unbounded_above,infinite_zero h⟩

end BeattyReturn
end
