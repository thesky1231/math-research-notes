import Mathlib

/-!
# Six distinct indices in OEIS A105403

AI-assisted formalization for @thesky1231. The two definitions follow the
Left to Solve statement formalized by @divmxnd0x. The four initial indices
are recorded in OEIS A105403. The pair with largest
prime factor 79 was exhibited by @TerryFYL in Open Math Agents pull request 159231
(https://github.com/lefttosolve2/open-math-agents/pull/159231).
The pair with common largest prime factor 199 was found by independently
searching smooth neighbours using the data of Mulder, Sterner and van Woerden
(https://zenodo.org/records/18234089). For every displayed pair this file
checks primality of the endpoints, a proper divisor of each intervening
integer, and both complete factorizations of the shifted endpoints.
-/

namespace SmoothPrimeIndices

/-- Largest prime factor, with value 0 for inputs 0 and 1. -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- One-based enumeration of the primes, as used by OEIS A105403. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

private def smallPrime (r : ℕ) : Bool :=
  decide (2 ≤ r) && (List.range (r.sqrt - 1)).all fun i => r % (i+2) != 0

private theorem smallPrime_sound {r} (h : smallPrime r = true) : r.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hb hd => ?_⟩
  have t := List.all_eq_true.mp h.2 (m-2) (List.mem_range.mpr (by omega))
  have eq : m-2+2 = m := by omega
  change (r % (m-2+2) != 0) = true at t
  simp [eq, Nat.mod_eq_zero_of_dvd hd] at t

/-- Binary repeated squaring keeps every intermediate residue below the modulus. -/
private def powMod (p a : ℕ) (e : ℕ) : ℕ :=
  if h : e = 0 then 1 % p else
    let b := powMod p a (e/2)
    (if e%2=0 then b*b else b*b*a) % p
termination_by e
decreasing_by omega

private theorem powMod_lt (p a e : ℕ) (hp : 0 < p) : powMod p a e < p := by
  rw [powMod]; split <;> exact Nat.mod_lt _ hp

private theorem powMod_cast (p a e : ℕ) : (powMod p a e : ZMod p) = (a : ZMod p)^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]; split
    · rename_i h; simp [h, ZMod.natCast_mod]
    · rename_i h
      have small := ih (e/2) (by omega)
      split
      · rename_i he
        simp only [ZMod.natCast_mod, Nat.cast_mul, small]
        rw [← pow_add]; congr 1; omega
      · rename_i he
        simp only [ZMod.natCast_mod, Nat.cast_mul, small]
        rw [← pow_add, ← pow_succ]; congr 1; omega

private theorem prime_factor_mem {r : ℕ} (hr : r.Prime) {ds : List ℕ}
    (hp : ∀ x ∈ ds, x.Prime) (hd : r ∣ ds.prod) : r ∈ ds := by
  induction ds with
  | nil => simp [hr.not_dvd_one] at hd
  | cons x xs ih =>
    rw [List.prod_cons, hr.dvd_mul] at hd
    rcases hd with h | h
    · rcases (Nat.dvd_prime (hp x (by simp))).mp h with eq | eq
      · exact (hr.ne_one eq).elim
      · simp [eq]
    · exact List.mem_cons_of_mem _ (ih (by intro d hd; exact hp d (by simp [hd])) h)

private def primeCheck (p a : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p ∧ fs.prod = p-1 ∧ powMod p a (p-1) = 1) &&
    fs.all fun r => smallPrime r && decide (powMod p a ((p-1)/r) ≠ 1)

private theorem prime_sound {p a fs} (h : primeCheck p a fs = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,he,ha⟩,hall⟩ := h
  have each (r : ℕ) (hr : r ∈ fs) : r.Prime ∧ powMod p a ((p-1)/r) ≠ 1 := by
    have j := List.all_eq_true.mp hall r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at j
    exact ⟨smallPrime_sound j.1,j.2⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod_cast, ha]; simp
  · intro q hq hd hc
    have hm := prime_factor_mem hq (ds := fs) (fun r hr => (each r hr).1) (he.symm ▸ hd)
    apply (each q hm).2
    rw [← powMod_cast] at hc
    have hp0 : 0 < p := by omega
    have hv := congrArg ZMod.val (hc.trans (Nat.cast_one (R := ZMod p)).symm)
    simpa only [ZMod.val_natCast_of_lt (powMod_lt p a ((p-1)/q) hp0),
      ZMod.val_natCast_of_lt hp] using hv

private def gapCheck (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ d < a ∧ a % d = 0) && gapCheck (a+1) ds

private theorem gap_sound {a : ℕ} {ds : List ℕ} (hc : gapCheck a ds = true)
    {k : ℕ} (hk : a ≤ k) (hk' : k < a + ds.length) : ¬ k.Prime := by
  induction ds generalizing a with
  | nil => simp at hk'; omega
  | cons d ds ih =>
    obtain ⟨⟨hd,hlt,hmod⟩,ht⟩ := (show (1 < d ∧ d < a ∧ a % d = 0) ∧ gapCheck (a+1) ds = true by
      simpa only [gapCheck, Bool.and_eq_true, decide_eq_true_eq] using hc)
    by_cases he : k = a
    · subst k
      intro h
      rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hmod) with e | e <;> omega
    · apply ih ht (by omega)
      simp only [List.length_cons] at hk'
      omega

private def largestCheck (m r : ℕ) (fs : List ℕ) : Bool :=
  decide (0 < m ∧ fs.prod = m ∧ r ∈ fs) && fs.all fun d => smallPrime d && decide (d ≤ r)

private theorem largest_sound {m r : ℕ} {fs : List ℕ} (hc : largestCheck m r fs = true) : gpf m = r := by
  simp only [largestCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hm,he,hr⟩,hall⟩ := hc
  have each (d : ℕ) (hd : d ∈ fs) : d.Prime ∧ d ≤ r := by
    have h := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨smallPrime_sound h.1,h.2⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    have h := Nat.mem_primeFactors.mp hd
    exact (each d (prime_factor_mem h.1 (fun x hx => (each x hx).1) (he.symm ▸ h.2.1))).2
  · apply Finset.le_sup (f := id)
    apply Nat.mem_primeFactors.mpr
    refine ⟨(each r hr).1, ?_, hm.ne'⟩
    rw [← he]
    exact List.dvd_prod hr

/-- The displayed primes are consecutive, with a common specified largest shifted factor. -/
structure PairAt (p q r : ℕ) : Prop where
  left : p.Prime
  right : q.Prime
  lt : p < q
  consecutive : ∀ k, p < k → k < q → ¬ k.Prime
  firstFactor : gpf (p-1) = r
  secondFactor : gpf (q-1) = r

private theorem pair_of_checks {p q r a b : ℕ} {pf qf ds : List ℕ}
    (hl : primeCheck p a pf = true) (hr : primeCheck q b qf = true)
    (fl : largestCheck (p-1) r pf = true) (fr : largestCheck (q-1) r qf = true)
    (hd : p+1+ds.length = q) (hg : gapCheck (p+1) ds = true) : PairAt p q r := by
  exact ⟨prime_sound hl, prime_sound hr, by omega,
    fun k h1 h2 => gap_sound hg (by omega) (by omega), largest_sound fl, largest_sound fr⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 3 share shifted largest factor 2. -/
theorem pair_3 : PairAt 3 5 2 := by
  apply pair_of_checks (a := 2) (b := 2)
    (pf := [2])
    (qf := [2, 2])
    (ds := [2]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 113 share shifted largest factor 7. -/
theorem pair_113 : PairAt 113 127 7 := by
  apply pair_of_checks (a := 3) (b := 3)
    (pf := [2, 2, 2, 2, 7])
    (qf := [2, 3, 3, 7])
    (ds := [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 241 share shifted largest factor 5. -/
theorem pair_241 : PairAt 241 251 5 := by
  apply pair_of_checks (a := 7) (b := 6)
    (pf := [2, 2, 2, 2, 3, 5])
    (qf := [2, 5, 5, 5])
    (ds := [2, 3, 2, 5, 2, 13, 2, 3, 2]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 1327 share shifted largest factor 17. -/
theorem pair_1327 : PairAt 1327 1361 17 := by
  apply pair_of_checks (a := 3) (b := 3)
    (pf := [2, 3, 13, 17])
    (qf := [2, 2, 2, 2, 5, 17])
    (ds := [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3,
        2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5,
        2, 23, 2, 3, 2]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 17156653171081601 share shifted largest factor 79. -/
theorem pair_17156653171081601 : PairAt 17156653171081601 17156653171081759 79 := by
  apply pair_of_checks (a := 3) (b := 3)
    (pf := [2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 19, 31, 43, 47, 71, 73, 79])
    (qf := [2, 3, 3, 3, 3, 3, 17, 23, 23, 23, 23, 29, 41, 79, 79])
    (ds := [2, 157, 2, 3, 2, 53, 2, 91583, 2, 3, 2, 7, 2, 5,
        2, 3, 2, 13, 2, 45131, 2, 3, 2, 5, 2, 7, 2, 3,
        2, 31, 2, 11, 2, 3, 2, 1361, 2, 17, 2, 3, 2, 23,
        2, 5, 2, 3, 2, 463, 2, 8503283, 2, 3, 2, 5, 2, 19,
        2, 3, 2, 37, 2, 3294541, 2, 3, 2, 23993, 2, 7, 2, 3,
        2, 17, 2, 5, 2, 3, 2, 79, 2, 121763, 2, 3, 2, 5,
        2, 103, 2, 3, 2, 59, 2, 31, 2, 3, 2, 7, 2, 11,
        2, 3, 2, 22433, 2, 5, 2, 3, 2, 337, 2, 7, 2, 3,
        2, 5, 2, 41, 2, 3, 2, 11, 2, 13, 2, 3, 2, 101,
        2, 29, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17,
        2, 3, 2, 5, 2, 2129, 2, 3, 2, 67, 2, 7, 2, 3,
        2, 3023, 2]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Primes starting at 621605225034194501 share shifted largest factor 199. -/
theorem pair_621605225034194501 : PairAt 621605225034194501 621605225034194899 199 := by
  apply pair_of_checks (a := 2) (b := 2)
    (pf := [2, 2, 5, 5, 5, 11, 23, 23, 41, 43, 61, 67, 149, 199])
    (qf := [2, 3, 7, 7, 19, 47, 47, 47, 163, 173, 191, 199])
    (ds := [2, 17, 2, 3, 2, 35051, 2, 3413, 2, 3, 2, 7, 2, 5,
        2, 3, 2, 223, 2, 906613, 2, 3, 2, 5, 2, 7, 2, 3,
        2, 13, 2, 11, 2, 3, 2, 17, 2, 151, 2, 3, 2, 31,
        2, 5, 2, 3, 2, 25469, 2, 5762459, 2, 3, 2, 5, 2, 13,
        2, 3, 2, 61, 2, 1549, 2, 3, 2, 67, 2, 7, 2, 3,
        2, 140227, 2, 5, 2, 3, 2, 11173, 2, 340633, 2, 3, 2, 5,
        2, 10321, 2, 3, 2, 2890523, 2, 427733, 2, 3, 2, 7, 2, 11,
        2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3,
        2, 5, 2, 5154823, 2, 3, 2, 11, 2, 41, 2, 3, 2, 12613,
        2, 43, 2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 9769139,
        2, 3, 2, 5, 2, 154799, 2, 3, 2, 19, 2, 7, 2, 3,
        2, 666901, 2, 11159, 2, 3, 2, 47, 2, 5, 2, 3, 2, 1163,
        2, 83, 2, 3, 2, 5, 2, 432401419, 2, 3, 2, 7, 2, 61,
        2, 3, 2, 11, 2, 19, 2, 3, 2, 281, 2, 5, 2, 3,
        2, 109, 2, 67, 2, 3, 2, 5, 2, 17, 2, 3, 2, 18461,
        2, 13, 2, 3, 2, 444803, 2, 29, 2, 3, 2, 7, 2, 5,
        2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3,
        2, 17, 2, 5241983, 2, 3, 2, 271, 2, 97, 2, 3, 2, 11,
        2, 5, 2, 3, 2, 157, 2, 431, 2, 3, 2, 5, 2, 137,
        2, 3, 2, 71, 2, 1877, 2, 3, 2, 29, 2, 7, 2, 3,
        2, 547, 2, 5, 2, 3, 2, 414017, 2, 13, 2, 3, 2, 5,
        2, 11, 2, 3, 2, 43, 2, 19, 2, 3, 2, 7, 2, 17,
        2, 3, 2, 111467, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3,
        2, 5, 2, 2153, 2, 3, 2, 139, 2, 125707, 2, 3, 2, 37,
        2, 701, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 47,
        2, 3, 2, 5, 2, 9697, 2, 3, 2, 712067, 2, 7, 2, 3,
        2, 503351, 2, 13, 2, 3, 2, 19301, 2, 5, 2, 3, 2, 19,
        2, 89, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 29,
        2, 3, 2, 227, 2]) <;> decide +kernel

/-- The one-based prime index belonging to a prime starting value. -/
noncomputable def index (p : ℕ) : ℕ := Nat.count Nat.Prime p + 1

private theorem indexed_pair {p q r : ℕ} (h : PairAt p q r) :
    prime (index p) = p ∧ prime (index p + 1) = q := by
  let i := Nat.count Nat.Prime p
  let j := Nat.count Nat.Prime q
  have hp : Nat.nth Nat.Prime i = p := Nat.nth_count h.left
  have hq : Nat.nth Nat.Prime j = q := Nat.nth_count h.right
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := mono.lt_iff_lt.mp (by rw [hp,hq]; exact h.lt)
  have enext : i + 1 = j := by
    by_contra hn
    have l := mono (show i < i+1 by omega)
    have u := mono (show i+1 < j by omega)
    rw [hp] at l
    rw [hq] at u
    exact h.consecutive _ l u (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  constructor
  · simpa [prime,index,i] using hp
  · change Nat.nth Nat.Prime (i+1+1-1) = q
    simpa only [Nat.add_sub_cancel, enext] using hq

private def starts : Fin 6 → ℕ := ![3,113,241,1327,17156653171081601,621605225034194501]
private def ends : Fin 6 → ℕ := ![5,127,251,1361,17156653171081759,621605225034194899]
private def largest : Fin 6 → ℕ := ![2,7,5,17,79,199]

private theorem six_pairs (i : Fin 6) : PairAt (starts i) (ends i) (largest i) := by
  fin_cases i
  · exact pair_3
  · exact pair_113
  · exact pair_241
  · exact pair_1327
  · exact pair_17156653171081601
  · exact pair_621605225034194501

/-- At least six distinct one-based prime indices satisfy the predicate of OEIS A105403. -/
theorem six_distinct_indices : ∃ f : Fin 6 ↪ ℕ, ∀ i, 1 ≤ f i ∧
    gpf (prime (f i)-1) = gpf (prime (f i+1)-1) := by
  have inj : Function.Injective starts := by decide +kernel
  let emb : Fin 6 ↪ ℕ := ⟨fun i => index (starts i), by
    intro i j e
    apply inj
    simpa only [(indexed_pair (six_pairs i)).1, (indexed_pair (six_pairs j)).1] using congrArg prime e⟩
  refine ⟨emb, fun i => ?_⟩
  change 1 ≤ index (starts i) ∧ gpf (prime (index (starts i))-1) = gpf (prime (index (starts i)+1)-1)
  obtain ⟨hl,hr⟩ := indexed_pair (six_pairs i)
  exact ⟨by unfold index; omega, by rw [hl,hr,(six_pairs i).firstFactor,(six_pairs i).secondFactor]⟩

end SmoothPrimeIndices
