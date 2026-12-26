import NioSeven

/-!
# How many odd parts can occur in a prefix of A289194?

The bound is independent of recurrence. In the first N entries, if D
different odd parts occur then N ≤ D * (1 + 128 * 11^(D+1)).
-/

namespace NioSeven
open Finset

-- The zero-based indexing and the predicate agree with the A289194
-- statement credited to Sudharsan Rajendiran.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/statements/oeis-a289194.lean
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧ (∀ k ≤ n, a k ≠ m) ∧ NoIsolatedOne (a n * m)} (a (n + 1))

private def budget (d : ℕ) := 128 * 11^d - 8*d - 25

private theorem space (d : ℕ) :
    11 * budget d + 235 + 60*d ≤ budget (d+1) := by
  have low : d < 11^d :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) d)
  unfold budget
  rw [pow_succ]
  omega

private theorem growing : Monotone budget :=
  monotone_nat_of_le_succ (fun d => by have := space d; omega)

private theorem avoid {x : ℕ} (hx : 0 < x) (F : Finset ℕ)
    (small : x ≤ 2^budget F.card) :
    ∃ y, Odd y ∧ y ∉ F ∧ y ≤ 2^budget (F.card+1) ∧ NoIsolatedOne (x*y) := by
  let d := F.card
  let t := Nat.clog 2 (x*(d+1))
  have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have lim : t ≤ budget d + d :=
    Nat.clog_le_of_le_pow (by rw [pow_add]; exact Nat.mul_le_mul small hd)
  have lt : t + 1 ≤ 2^(11 + 4*d) := by
    have a : 11^d ≤ (2^4)^d := Nat.pow_le_pow_left (by decide) _
    have b : d < (2^4)^d := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide) d)
    rw [pow_add,pow_mul]
    unfold budget at lim
    omega
  have ll : 256*(t+1)*(d+1) ≤ 2^(19 + 5*d) := by
    calc
      _ ≤ 2^8 * 2^(11 + 4*d) * 2^d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ lt) hd
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  obtain ⟨y,oy,out,limy,gy⟩ := odd_fresh hx F
  refine ⟨y,oy,out,limy.trans ?_,gy⟩
  calc
    _ ≤ 2^7 * (2^budget d)^11 * (2^(19+5*d))^12 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left small _))
        (Nat.pow_le_pow_left ll _)
    _ = 2^(7 + budget d * 11 + (19 + 5*d) * 12) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := space d; dsimp only [d] at *; omega)

private theorem shifted {u : ℕ} (e : ℕ) (h : NoIsolatedOne u) : NoIsolatedOne (2^e*u) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases h _ hi.2 with up | ⟨pos,lo⟩
  · left
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i+1-e=i-e+1 by omega]⟩
  · right
    refine ⟨by omega,?_⟩
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega,by rwa [show i-1-e=i-e-1 by omega]⟩

variable {a u e : ℕ → ℕ}

private theorem next_le (ha : IsSeq a) (odd : ∀ i, Odd (u i))
    (parts : ∀ i, a i = 2^(e i)*u i) (i : ℕ) (F : Finset ℕ)
    (seen : ∀ j ≤ i, u j ∈ F) (small : u i ≤ 2^budget F.card) :
    a (i+1) ≤ 2^budget (F.card+1) := by
  obtain ⟨y,oy,out,s,good⟩ := avoid (odd i).pos F small
  apply le_trans _ s
  apply (ha.2 i).2
  refine ⟨oy.pos,?_,?_⟩
  · intro j hj eq
    rw [parts] at eq
    cases ee : e j with
    | zero =>
      rw [ee,pow_zero,one_mul] at eq
      exact out (eq ▸ seen j hj)
    | succ k =>
      rw [ee,pow_succ',mul_assoc] at eq
      have h : 2 ∣ y := ⟨_,eq.symm⟩
      exact (Nat.not_even_iff_odd.mpr oy) (even_iff_two_dvd.mpr h)
  · rw [parts,mul_assoc]
    exact shifted _ good

private theorem prefix_parts (ha : IsSeq a) (odd : ∀ i, Odd (u i))
    (parts : ∀ i, a i = 2^(e i)*u i) (n : ℕ) :
    ∀ i < n, u i ≤ 2^budget ((range n).image u).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    let F := (range n).image u
    rw [range_add_one,image_insert]
    have le : F.card ≤ (insert (u n) F).card := card_le_card (subset_insert _ _)
    have weak (j) (hj : j < n) : u j ≤ 2^budget (insert (u n) F).card :=
      (ih j hj).trans (Nat.pow_le_pow_right (by decide) (growing le))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · by_cases old : u i ∈ (range i).image u
      · obtain ⟨j,hj,eq⟩ := mem_image.mp old
        exact eq.ge.trans (weak j (mem_range.mp hj))
      rw [card_insert_of_notMem old]
      have l : u i ≤ a i := by rw [parts]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      apply l.trans
      cases i with
      | zero =>
        rw [ha.1]
        exact Nat.one_le_two_pow
      | succ k =>
        exact next_le ha odd parts k _ (fun j h => mem_image_of_mem u (mem_range.mpr (Nat.lt_succ_of_le h)))
          (ih k (by omega))
    exact weak i lt

private theorem injective (ha : IsSeq a) : Function.Injective a := by
  have diff {i j : ℕ} (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (ha.2 j).1.2.1 i (by omega)
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun h => diff h eq.symm)) (le_of_not_gt (fun h => diff h eq))

/-- An unconditional prefix bound, with the odd-part factorization given explicitly. -/
theorem profile (ha : IsSeq a) (odd : ∀ i, Odd (u i)) (parts : ∀ i, a i = 2^(e i)*u i) (N : ℕ) :
    let D := ((range N).image u).card
    N ≤ D * (1 + 128 * 11^(D+1)) := by
  let F := (range N).image u
  let K := 128*11^(F.card+1)
  have bound (i) (hi : i < N) : a i ≤ 2^K := by
    cases i with
    | zero => rw [ha.1]; exact Nat.one_le_two_pow
    | succ i =>
      have h := next_le ha odd parts i F (fun j hj =>
        mem_image_of_mem u (mem_range.mpr (by omega))) (prefix_parts ha odd parts N i (by omega))
      exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold budget K; omega))
  have incl : (range N).image a ⊆
      (F ×ˢ range (1+K)).image (fun p : ℕ × ℕ => 2^p.2*p.1) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have ie : 2^(e i) ≤ a i := by rw [parts]; exact Nat.le_mul_of_pos_right _ (odd i).pos
    have step := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (ie.trans (bound i (mem_range.mp hi)))
    exact mem_image.mpr ⟨(u i,e i),mem_product.mpr ⟨mem_image_of_mem u hi,
      mem_range.mpr (by omega)⟩,(parts i).symm⟩
  have size := (card_le_card incl).trans card_image_le
  rw [card_image_of_injective _ (injective ha),card_range,card_product,card_range] at size
  exact size

/-- The odd parts and their exponents exist simultaneously for the entire sequence. -/
theorem odd_part_growth (ha : IsSeq a) :
    ∃ u e : ℕ → ℕ, (∀ i, Odd (u i)) ∧ (∀ i, a i = 2^(e i)*u i) ∧
      ∀ N : ℕ, let D := ((range N).image u).card
        N ≤ D * (1 + 128 * 11^(D+1)) := by
  have pos (i : ℕ) : 0 < a i := by
    cases i with
    | zero => simp [ha.1]
    | succ i => exact (ha.2 i).1.1
  choose e u odd parts using fun i => Nat.exists_eq_two_pow_mul_odd (pos i).ne'
  exact ⟨u,e,odd,parts,profile ha odd parts⟩

end NioSeven
