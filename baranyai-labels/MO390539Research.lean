import Mathlib

/-!
The definitions M and IsColoring are from the Left to Solve statement by @lightsmite.
https://github.com/lefttosolve2/open-math-agents/blob/79b9120830d39b0222e37847188cabe1f76b9b9f/statements/mo-390539.lean
Distributed under Apache-2.0. See LICENSE and NOTICE.
-/
namespace OMA.S_mo_390539

/-- The number of colors `M = (k/N) · (N choose k)` (exact division, equal to `(N-1) choose (k-1)`). -/
def M (k N : ℕ) : ℕ := k * N.choose k / N

/-- `s ↦ f(s) mod M` is a coloring function for `k` and `N`: two `k`-subsets of `{0, …, N-1}`
(given by their increasing enumerations `a`, `b`) of the same color are equal or disjoint. -/
def IsColoring (k N : ℕ) (f : (Fin k → ℕ) → ℤ) : Prop :=
  ∀ a b : Fin k → ℕ, StrictMono a → StrictMono b → (∀ i, a i < N) → (∀ i, b i < N) →
    f a % (M k N : ℤ) = f b % (M k N : ℤ) → a = b ∨ Disjoint (Set.range a) (Set.range b)

end OMA.S_mo_390539


/-!
# Finite obstruction on a single star

-- Credit: @thesky1231, with AI assistance from OpenAI Codex (gpt-6.3-astra).
-- Source: https://mathoverflow.net/questions/390539 (Ronald Watro).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124549 (formal statement by @lightsmite).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/271818 (complete-star observation by @1-13rm0d).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371965 (parent unbounded-growth question by @snowmanonice).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375629 (separate bounded-growth result by @qtyan0721).

Write k = K+1, use edges through 0, and let d > 1 divide K.
The residues on the star form a complete residue system modulo the
palette size. Charge a predicted zero modulo d by d-1, all other
predictions by -1. Correct predictions give zero total charge when
d divides the palette size.

At n = K*m+t available tail vertices, where the cutoff is t, the
aggregate charge of a fixed rule has (K+1)-st forward difference zero.
Split off the largest entry to lower the tuple length by one. If the
rule is correct at the K+1 equally spaced test levels, extrapolation
forces zero charge for all m. But one can choose m so the star size is
1 modulo d. This is impossible for any assignment of charges.
The extrapolated level uses the predictor alone. No correctness of that
predictor, or even colouring, outside the finite test is needed.

The finite test uses no growth hypothesis. The companion branch about
arbitrary unbounded labels with repeated local changes remains open.
-/

namespace MO390539.Star
open OMA.S_mo_390539 Finset fwdDiff

/-- All strictly increasing r-tuples in [0,n), organised by their maximum. -/
def choices : (r : ℕ) → ℕ → Finset (Fin r → ℕ)
  | 0, _ => {Fin.elim0}
  | r+1, n => (range n).biUnion fun j =>
      (choices r j).image fun a => Fin.snoc a j

theorem choices_add (r n : ℕ) :
    choices (r+1) (n+1) =
      ((choices r n).image fun a => Fin.snoc a n) ∪ choices (r+1) n := by
  rw [choices, range_add_one, biUnion_insert, choices]

theorem choices_disjoint (r n : ℕ) :
    Disjoint ((choices r n).image fun a => Fin.snoc a n) (choices (r+1) n) := by
  rw [disjoint_left, choices]
  rintro _ h h'
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  obtain ⟨j, hj, hm⟩ := mem_biUnion.mp h'
  obtain ⟨b, _, eq⟩ := mem_image.mp hm
  exact (mem_range.mp hj).ne (Fin.snoc_injective2 eq).2

theorem choices_card (r n : ℕ) : (choices r n).card = n.choose r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [choices]
    | succ r => simp [choices]
  | succ n ih =>
    cases r with
    | zero => simp [choices]
    | succ r =>
      rw [choices_add, card_union_of_disjoint (choices_disjoint _ _),
        card_image_of_injOn, ih, ih, Nat.choose_succ_succ]
      exact (Fin.snoc_left_injective (α := fun _ => ℕ) n).injOn

theorem choices_spec {r n : ℕ} {a : Fin r → ℕ} (ha : a ∈ choices r n) :
    StrictMono a ∧ ∀ i, a i < n := by
  induction r generalizing n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    rw [choices] at ha
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
    obtain ⟨mono, lt⟩ := ih hb
    have l := mem_range.mp hj
    constructor
    · intro u v huv
      induction v using Fin.lastCases with
      | last =>
        induction u using Fin.lastCases with
        | last => exact (lt_irrefl _ huv).elim
        | cast i => simpa using lt i
      | cast v =>
        induction u using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) huv).elim
        | cast u => simpa using mono (show u < v by simpa using huv)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using l
      | cast i => simpa using (lt i).trans l

/-- The increment at n is the contribution from tuples ending in n. -/
theorem choices_diff {r : ℕ} (w : (Fin (r+1) → ℕ) → ℤ) (n : ℕ) :
    (∑ a ∈ choices (r+1) (n+1), w a) - (∑ a ∈ choices (r+1) n, w a) =
    ∑ a ∈ choices r n, w (Fin.snoc a n) := by
  rw [choices_add, sum_union (choices_disjoint _ _), sum_image, add_sub_cancel_right]
  exact (Fin.snoc_left_injective (α := fun _ => ℕ) n).injOn

/-- If all scores depend only on the residues of the coordinates, then
on each block progression the sum has degree at most the tuple length. -/
theorem periodic_sum {r P : ℕ} (w : (Fin r → ℕ) → ℤ)
    (H : ℕ) (hw : ∀ a b, (∀ i, a i = b i ∨ (H ≤ a i ∧ H ≤ b i ∧ a i % P = b i % P)) → w a = w b) (t : ℕ) (ht : H ≤ t) :
    (Δ_[1] ^[r+1] (fun m : ℕ => ∑ a ∈ choices r (P*m+t), w a)) = 0 := by
  induction r generalizing t with
  | zero =>
    funext m
    simp [fwdDiff, choices]
  | succ r ih =>
    let g (i : ℕ) (m : ℕ) := ∑ a ∈ choices r (P*m+(t+i)), w (Fin.snoc a (t+i))
    have diff :
        Δ_[1] (fun m : ℕ => ∑ a ∈ choices (r+1) (P*m+t), w a) =
          ∑ i ∈ range P, g i := by
      funext m
      rw [Finset.sum_apply]
      have telesc := sum_range_sub
        (fun i => ∑ a ∈ choices (r+1) (P*m+t+i), w a) P
      dsimp [fwdDiff]
      simp only [add_zero] at telesc
      rw [show P*(m+1)+t = P*m+t+P by ring, ← telesc]
      apply sum_congr rfl
      intro i _
      rw [← add_assoc, choices_diff, add_assoc]
      apply sum_congr rfl
      intro a _
      apply hw
      intro j
      induction j using Fin.lastCases with
      | last =>
        right
        simp only [Fin.snoc_last]
        exact ⟨by omega, by omega, Nat.mul_add_mod P m (t+i)⟩
      | cast j => simp
    rw [Function.iterate_succ_apply, diff, fwdDiff_iter_finsetSum]
    apply sum_eq_zero
    intro i _
    apply ih (fun a => w (Fin.snoc a (t+i))) _ (t+i) (by omega)
    intro a b hab
    apply hw
    intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simpa using hab j

/-- Scaling the step of a constant top difference multiplies it by the
step raised to its order. -/
theorem scale {r : ℕ} {f : ℕ → ℤ} {c : ℤ}
    (h : ∀ n, (Δ_[1] ^[r] f) n = c) (b : ℕ) :
    ∀ n, (Δ_[b] ^[r] f) n = (b : ℤ)^r * c := by
  induction r generalizing f with
  | zero => simpa using h
  | succ r ih =>
    have diff : Δ_[b] f = ∑ i ∈ range b, fun n => Δ_[1] f (n+i) := by
      funext n
      rw [Finset.sum_apply]
      simpa only [fwdDiff, add_assoc, add_zero] using
        (sum_range_sub (fun i => f (n+i)) b).symm
    intro n
    rw [Function.iterate_succ_apply, diff, fwdDiff_iter_finsetSum, Finset.sum_apply]
    calc
      _ = ∑ _i ∈ range b, (b : ℤ)^r * c := by
        refine sum_congr rfl fun i _ => ih (f := fun m => Δ_[1] f (m+i)) ?_ n
        intro m
        rw [fwdDiff_iter_comp_add]
        simpa only [Function.iterate_succ_apply] using h (m+i)
      _ = _ := by simp [pow_succ]; ring

/-- A sequence of degree at most r vanishing at r+1 equally spaced points
vanishes everywhere, including at earlier indices. -/
theorem lower (r a b : ℕ) (hb : 0 < b) (f : ℕ → ℤ)
    (hd : Δ_[1] ^[r+1] f = 0) (hz : ∀ j ≤ r, f (a+b*j) = 0) : Δ_[1] ^[r] f = 0 := by
  have constant (n : ℕ) : (Δ_[1] ^[r] f) n = (Δ_[1] ^[r] f) 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hd
      have eq := congrFun hd n
      change (Δ_[1] ^[r] f) (n+1) - (Δ_[1] ^[r] f) n = 0 at eq
      exact (sub_eq_zero.mp eq).trans ih
  have step : (Δ_[b] ^[r] f) a = 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro j hj
    rw [show j • b = j * b from rfl, mul_comm j, hz j (mem_range_succ_iff.mp hj), smul_zero]
  rw [scale constant b a] at step
  have top : Δ_[1] ^[r] f = 0 := by
    funext n
    exact (constant n).trans ((mul_eq_zero.mp step).resolve_left (by positivity))
  exact top

theorem extrapolate (r a b : ℕ) (hb : 0 < b) (f : ℕ → ℤ)
    (hd : Δ_[1] ^[r+1] f = 0) (hz : ∀ j ≤ r, f (a+b*j) = 0) : f = 0 := by
  induction r with
  | zero => simpa using lower 0 a b hb f hd hz
  | succ r ih =>
    exact ih (lower (r+1) a b hb f hd hz) (fun j hj => hz j (by omega))

/-- Prepend vertex 0 and shift the tail to positive vertices. -/
def star {r : ℕ} (a : Fin r → ℕ) : Fin (r+1) → ℕ := Fin.cons 0 (fun i => a i+1)

theorem star_spec {r n : ℕ} {a : Fin r → ℕ} (ha : a ∈ choices r n) :
    StrictMono (star a) ∧ (∀ i, star a i < n+1) ∧ 0 ∈ Set.range (star a) := by
  obtain ⟨mono, lt⟩ := choices_spec ha
  refine ⟨Fin.strictMono_cons.mpr ⟨fun i => Nat.succ_pos _,
    fun _ _ h => Nat.succ_lt_succ (mono h)⟩, ?_, 0, by simp [star]⟩
  intro i
  induction i using Fin.cases with
  | zero => simp [star]
  | succ i => simpa [star] using lt i

def charge (d : ℕ) (x : ℤ) : ℤ := (if x % (d : ℤ) = 0 then (d : ℤ) else 0) - 1

theorem charge_ne {d : ℕ} (hd : 1 < d) (x : ℤ) : charge d x ≠ 0 := by
  unfold charge
  split <;> omega

theorem charge_sum {d m : ℕ} (hd : 1 < d) (hm : d ∣ m) :
    ∑ x ∈ range m, charge d x = 0 := by
  obtain ⟨r, rfl⟩ := hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    have block (x : ℕ) (hx : x ∈ range d) :
        charge d (↑(d*r+x)) = (if x = 0 then (d : ℤ) else 0) - 1 := by
      unfold charge
      rw [← Int.natCast_emod, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hx)]
      simp
    rw [sum_congr rfl block, sum_sub_distrib, sum_ite_eq']
    simp [show 0 < d by omega]

theorem palette (r n : ℕ) : M (r+1) (n+1) = n.choose r := by
  unfold M
  apply Nat.div_eq_of_eq_mul_right (Nat.succ_pos n)
  exact (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n r).symm

/-- Since every edge through 0 meets every other one, the residues on
this star form a complete residue system. Projecting to a divisor of
the palette gives a vanishing charge. -/
theorem balanced {r n d : ℕ} (hle : r ≤ n) (hd : 1 < d) (hm : d ∣ n.choose r)
    (f : (Fin (r+1) → ℕ) → ℤ) (hf : IsColoring (r+1) (n+1) f) :
    ∑ a ∈ choices r n, charge d (f (star a)) = 0 := by
  let c (a : Fin r → ℕ) := (f (star a) % (n.choose r : ℤ)).toNat
  have pos : 0 < (n.choose r : ℤ) := by exact_mod_cast Nat.choose_pos hle
  have val (a : Fin r → ℕ) : (c a : ℤ) = f (star a) % (n.choose r : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have inj : Set.InjOn c (↑(choices r n)) := by
    intro a ha b hb heq
    obtain ⟨ma, la, za⟩ := star_spec ha
    obtain ⟨mb, lb, zb⟩ := star_spec hb
    have eq : f (star a) % (M (r+1) (n+1) : ℤ) =
        f (star b) % (M (r+1) (n+1) : ℤ) := by
      rw [palette, ← val, ← val, heq]
    rcases hf _ _ ma mb la lb eq with h | h
    · funext i
      simpa [star] using congrFun h i.succ
    · exact (Set.disjoint_left.mp h za zb).elim
  have image_eq : (choices r n).image c = range (n.choose r) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      apply mem_range.mpr
      have lt : (c a : ℤ) < (n.choose r : ℤ) := by
        rw [val]
        exact Int.emod_lt_of_pos _ pos
      exact_mod_cast lt
    · rw [card_image_of_injOn inj, choices_card, card_range]
  calc
    _ = ∑ a ∈ choices r n, charge d (c a) := by
      apply sum_congr rfl
      intro a _
      rw [val]
      unfold charge
      rw [Int.emod_emod_of_dvd _ (show (d : ℤ) ∣ (n.choose r : ℤ) by exact_mod_cast hm)]
    _ = ∑ x ∈ (choices r n).image c, charge d x := (sum_image (f := fun x : ℕ => charge d x) inj).symm
    _ = 0 := by rw [image_eq]; exact charge_sum hd hm

/-- Coordinate information available to a classifier: exact values on a
finite prefix and residues elsewhere. -/
def feature (P H x : ℕ) : ℕ := if x < H then x else H + x % P

/-- A finite test on a single star.  Above the cutoff t only the
residue of each tail coordinate can be used by the predictor. -/
theorem finite_test {K P d a b t : ℕ} {f : (Fin (K+1) → ℕ) → ℤ}
    (hd : 1 < d) (hb : 0 < b)
    (hle : K ≤ t) (hne : ∃ m, ¬ d ∣ (P*m+t).choose K)
    (hm : ∀ j ≤ K, d ∣ (P*(a+b*j)+t).choose K)
    (good : ∀ j ≤ K, IsColoring (K+1) (P*(a+b*j)+t+1) f)
    (g : (Fin K → ℕ) → Prop) :
    ∃ u : Fin K → ℕ, StrictMono u ∧ (∀ i, u i < P*(a+b*K)+t) ∧
      ¬ (f (star u) % (d : ℤ) = 0 ↔ g (fun i => feature P t (u i))) := by
  classical
  by_contra hbad
  have hg (u : Fin K → ℕ) (hu : StrictMono u) (hbound : ∀ i, u i < P*(a+b*K)+t) :
      f (star u) % (d : ℤ) = 0 ↔ g (fun i => feature P t (u i)) := by
    by_contra hn
    exact hbad ⟨u, hu, hbound, hn⟩
  let w (u : Fin K → ℕ) := (if g (fun i => feature P t (u i)) then (d : ℤ) else 0) - 1
  have hw (u v : Fin K → ℕ)
      (h : ∀ i, u i = v i ∨ (t ≤ u i ∧ t ≤ v i ∧ u i % P = v i % P)) :
      w u = w v := by
    have same : (fun i => feature P t (u i)) = (fun i => feature P t (v i)) := by
      funext i
      rcases h i with eq | ⟨hu, hv, eq⟩
      · rw [eq]
      · simp [feature, not_lt.mpr hu, not_lt.mpr hv, eq]
    unfold w
    rw [same]
  let F (m : ℕ) := ∑ u ∈ choices K (P*m+t), w u
  have van : F = 0 := by
    refine extrapolate K a b hb F (periodic_sum w t hw t le_rfl) ?_
    intro j hj
    refine Eq.trans ?_ (balanced (hle.trans (Nat.le_add_left _ _)) hd (hm j hj) f (good j hj))
    unfold F
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨mono, lt⟩ := choices_spec hu
    have bound : P*(a+b*j)+t ≤ P*(a+b*K)+t := by gcongr
    unfold w charge
    simp only [hg u mono (fun i => (lt i).trans_le bound)]
  obtain ⟨m, hv⟩ := hne
  have z := congrFun van m
  change (∑ u ∈ choices K (P*m+t), w u) = 0 at z
  unfold w at z
  rw [sum_sub_distrib, sub_eq_zero] at z
  have dv : (d : ℤ) ∣ ((P*m+t).choose K : ℤ) := by
    rw [← choices_card,
      ← show (∑ _u ∈ choices K (P*m+t), (1 : ℤ)) = ((choices K (P*m+t)).card : ℤ) by simp,
      ← z]
    apply Finset.dvd_sum
    intro u _
    split
    · exact dvd_refl _
    · exact dvd_zero _
  exact hv (by exact_mod_cast dv)

theorem choose_avoids {d K s : ℕ} (hd : 1 < d) (hs : K.factorial*d ∣ s) :
    ¬ d ∣ (s+K).choose K := by
  have asc (r : ℕ) :
      (s+1).ascFactorial r ≡ (0+1).ascFactorial r [MOD K.factorial*d] := by
    induction r with
    | zero => exact Nat.ModEq.rfl
    | succ r ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      have h : s ≡ 0 [MOD K.factorial*d] := Nat.modEq_zero_iff_dvd.mpr hs
      exact ((h.add_right 1).add_right r).mul ih
  have mod : (s+K).choose K ≡ 1 [MOD d] := by
    apply Nat.ModEq.mul_left_cancel' K.factorial_ne_zero
    simpa only [Nat.ascFactorial_eq_factorial_mul_choose, zero_add, Nat.choose_self] using asc K
  intro h
  have hh : 1 ≡ 0 [MOD d] := mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
  exact (not_le.mpr hd) (Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp hh))

theorem choose_multiple {K d n : ℕ} (hk : 0 < K) (hn : 0 < n) (h : K*d ∣ n) :
    d ∣ n.choose K := by
  apply Nat.dvd_of_mul_dvd_mul_left hk
  rw [mul_comm K (n.choose K)]
  have eq := Nat.add_one_mul_choose_eq (n-1) (K-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at eq
  rw [← eq]
  exact dvd_mul_of_dvd_left h _

/-- The step size of the tested windows does not depend on the cutoff.
The extrapolation index used to derive the contradiction can be much larger. -/
theorem misclassification {K d H : ℕ} {f : (Fin (K+1) → ℕ) → ℤ}
    (hd : 1 < d) (hdiv : d ∣ K) (hK : 0 < K) :
    let t := K*(K+1)*d*H + K
    let a := (K+1)*(d-1)
    let b := (K+1)*d
    (∀ j ≤ K, IsColoring (K+1) (K*(a+b*j)+t+1) f) →
    ∀ g : (Fin K → ℕ) → Prop, ∃ u : Fin K → ℕ, StrictMono u ∧
      (∀ i, u i < K*(a+b*K)+t) ∧
      ¬ (f (star u) % (d : ℤ) = 0 ↔ g (fun i => feature K t (u i))) := by
  intro t a b good
  have hn : ∃ m, ¬ d ∣ (K*m+t).choose K := by
    refine ⟨(K+1)*d*H*(K.factorial-1), ?_⟩
    have e : K*((K+1)*d*H*(K.factorial-1))+t =
        K.factorial*d*(K*(K+1)*H)+K := by
      unfold t
      calc
        _ = K*(K+1)*d*H*(K.factorial-1+1)+K := by ring
        _ = _ := by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]; ring
    rw [e]
    exact choose_avoids hd (dvd_mul_right _ _)
  refine finite_test hd (by unfold b; positivity) (Nat.le_add_left _ _) hn ?_ good
  intro j _
  apply choose_multiple hK (by unfold t; positivity)
  have h : d ∣ a+1 := by
    unfold a
    rw [add_mul, one_mul, add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_refl d)
  have h' : K*d ∣ K*(a+1) := Nat.mul_dvd_mul_left K h
  have h'' : K*d ∣ K*(b*j) := ⟨(K+1)*j, by unfold b; ring⟩
  have h''' : K*d ∣ K*(K+1)*d*H := ⟨(K+1)*H, by ring⟩
  rw [show K*(a+b*j)+t = K*(a+1)+K*(b*j)+K*(K+1)*d*H by unfold t; ring]
  exact dvd_add (dvd_add h' h'') h'''

end MO390539.Star

namespace MO390539.Consequences
open OMA.S_mo_390539 MO390539.Star

theorem poly_congr {K d : ℕ} (p : MvPolynomial (Fin K) ℤ) (a b : Fin K → ℕ)
    (h : ∀ i, a i ≡ b i [MOD d]) :
    MvPolynomial.eval (fun i => (a i : ℤ)) p ≡
    MvPolynomial.eval (fun i => (b i : ℤ)) p [ZMOD (d : ℤ)] := by
  induction p using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact hp.mul (Int.natCast_modEq_iff.mpr (h i))

/-- For every k = K+1 ≥ 3, the labels on one star alone cannot be
given by a polynomial with integer coefficients, regardless of degree. -/
theorem no_polynomial {K : ℕ} (hK : 1 < K)
    (p : MvPolynomial (Fin (K+1)) ℤ) (f : (Fin (K+1) → ℕ) → ℤ)
    (hf : ∀ u : Fin K → ℕ, StrictMono u →
      f (MO390539.Star.star u) = MvPolynomial.eval (fun i => (MO390539.Star.star u i : ℤ)) p) :
    ∃ j ≤ K, ¬ IsColoring (K+1) (K*((K+1)*(K-1)+(K+1)*K*j)+K+1) f := by
  by_contra! good
  let g := fun u : Fin K → ℕ =>
    (MvPolynomial.eval (fun i => (MO390539.Star.star u i : ℤ)) p) % (K : ℤ) = 0
  have htest := misclassification (K := K) (d := K) (H := 0) (f := f) hK (dvd_refl _) (by omega)
  simp only [mul_zero, zero_add] at htest
  obtain ⟨u, hu, _, bad⟩ := htest good g
  apply bad
  rw [hf u hu]
  have same (i : Fin K) : u i ≡ feature K K (u i) [MOD K] := by
    unfold feature
    split
    · exact Nat.ModEq.rfl
    · show u i % K = (K + u i % K) % K
      simp
  have eq : ∀ i, MO390539.Star.star u i ≡ MO390539.Star.star (fun j => feature K K (u j)) i [MOD K] := by
    intro i
    induction i using Fin.cases with
    | zero => simp [MO390539.Star.star, Nat.ModEq]
    | succ i => simpa [MO390539.Star.star] using (same i).add_right 1
  have h := poly_congr p _ _ eq
  unfold Int.ModEq at h
  unfold g
  rw [h]

/-- Polynomial labels can have growth beyond the earlier bounded regime. -/
theorem polynomial_unbounded (K : ℕ) (hk : 1 < K) :
    let f := fun u : Fin (K+1) → ℕ => (u (Fin.last K) : ℤ) ^ (K+1)
    ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ u : Fin (K+1) → ℕ, StrictMono u ∧
      (∀ i, u i < (K+1)*m) ∧ C*M (K+1) ((K+1)*m) < (f u).natAbs := by
  intro f C
  let m := C + 1
  let n := (K+1)*C + K
  have hc : C < n := by unfold n; nlinarith
  have he : (K+1)*m = n+1 := by unfold m n; ring
  let u := fun i : Fin (K+1) => (K+1)*C + i.val
  refine ⟨m, Nat.succ_pos _, u, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_left hij _
  · rw [he]
    intro i
    have := i.isLt
    unfold u n
    omega
  · have feq : (f u).natAbs = n ^ (K+1) := by
      change ((n : ℤ) ^ (K+1)).natAbs = _
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [he, palette, feq, pow_succ, mul_comm (n ^ K)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_pow n K))
      (Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega : 0 < n) _))

/-- A bounded assignment for k = 3 whose parity cannot be read from
any finite prefix and the parities of the remaining tail coordinates. -/
def oscillating (u : Fin 3 → ℕ) : ℤ := (((u 2 / 2) % 2 : ℕ) : ℤ)

theorem oscillating_bounded :
    ∀ m : ℕ, 0 < m → ∀ u : Fin 3 → ℕ, StrictMono u →
      (∀ i, u i < 3*m) → (oscillating u).natAbs ≤ 1 * M 3 (3*m) := by
  intro m hm u _ _
  have le : 1 ≤ M 3 (3*m) := by
    have he : 3*m-1+1=3*m := by omega
    rw [← he]
    exact (palette 2 _).symm ▸ Nat.choose_pos (by omega)
  unfold oscillating
  omega

theorem oscillating_no_prefix (t : ℕ) (g : (Fin 2 → ℕ) → Prop) :
    ∃ u : Fin 2 → ℕ, StrictMono u ∧
      ¬ (oscillating (MO390539.Star.star u) % 2 = 0 ↔ g (fun i => feature 2 t (u i))) := by
  let u : Fin 2 → ℕ := ![0, 4*t+3]
  let v : Fin 2 → ℕ := ![0, 4*t+5]
  have hu : StrictMono u := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [u] at *
  have hv : StrictMono v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at *
  have eq : (fun i => feature 2 t (u i)) = fun i => feature 2 t (v i) := by
    funext i
    fin_cases i <;> simp [feature, u, v]
    split_ifs <;> omega
  by_contra h
  have h1 : oscillating (MO390539.Star.star u) % 2 = 0 := by
    change (((((4*t+3)+1)/2)%2 : ℕ) : ℤ) % 2 = 0
    omega
  have h2 : oscillating (MO390539.Star.star v) % 2 ≠ 0 := by
    change (((((4*t+5)+1)/2)%2 : ℕ) : ℤ) % 2 ≠ 0
    omega
  have test (x : Fin 2 → ℕ) (hx : StrictMono x) :
      oscillating (MO390539.Star.star x) % 2 = 0 ↔ g (fun i => feature 2 t (x i)) := by
    by_contra e
    exact h ⟨x, hx, e⟩
  exact h2 ((test v hv).mpr (eq ▸ (test u hu).mp h1))

end MO390539.Consequences

/-!
# MO 390539, a separate obstruction after deleting any finite set of vertices
Supplementary research by @thesky1231 with OpenAI Codex (gpt-6.3-astra).
Source: https://mathoverflow.net/questions/390539 (Ronald Watro).

Here k = 3. Edges meeting a fixed exceptional prefix can have arbitrary labels.
On the remaining triples, even just membership in the even class cannot be
a function of the three ordered input parities.
-/
namespace MO390539.Bulk
open OMA.S_mo_390539 MO390539.Star Finset fwdDiff

theorem mem_of_spec {r n : ℕ} (a : Fin r → ℕ) (ha : StrictMono a) (hb : ∀ i, a i < n) :
    a ∈ choices r n := by
  induction r generalizing n with
  | zero =>
    rw [choices, mem_singleton]
    exact Subsingleton.elim _ _
  | succ r ih =>
    rw [choices]
    apply mem_biUnion.mpr
    refine ⟨a (Fin.last r), mem_range.mpr (hb _), mem_image.mpr ?_⟩
    refine ⟨Fin.init a, ih _ ?_ ?_, Fin.snoc_init_self a⟩
    · intro i j hij
      exact ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · exact fun i => ha (Fin.castSucc_lt_last i)

def incidence (s : ℕ) (f : (Fin 3 → ℕ) → ℤ) (u : Fin 3 → ℕ) : ℤ :=
  ∑ i, charge 2 (f u) * (if u i < s then -2 else 1)

/-- Bijection from edge incidences to (colour, vertex) pairs. -/
theorem incidence_zero {N s : ℕ} (f : (Fin 3 → ℕ) → ℤ)
    (hN : 3 ≤ N) (hd : 2 ∣ M 3 N) (hf : IsColoring 3 N f) :
    ∑ u ∈ choices 3 N, incidence s f u = 0 := by
  let M0 := M 3 N
  have pal : M0 = (N-1).choose 2 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using palette 2 (N-1)
  have pos : 0 < (M0 : ℤ) := by rw [pal]; exact_mod_cast Nat.choose_pos (by omega)
  let E := (choices 3 N) ×ˢ (univ : Finset (Fin 3))
  let A := range M0 ×ˢ range N
  let c (u : Fin 3 → ℕ) := (f u % (M0 : ℤ)).toNat
  let φ (ui : (Fin 3 → ℕ) × Fin 3) := (c ui.1, ui.1 ui.2)
  have val (u : Fin 3 → ℕ) : (c u : ℤ) = f u % (M0 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have inj : Set.InjOn φ (↑E) := by
    rintro ⟨u,i⟩ hu ⟨v,j⟩ hv he
    obtain ⟨mu,bu⟩ := choices_spec (mem_product.mp hu).1
    obtain ⟨mv,bv⟩ := choices_spec (mem_product.mp hv).1
    have eq : c u = c v := congrArg Prod.fst he
    have ij : u i = v j := congrArg Prod.snd he
    have ce : f u % (M 3 N : ℤ) = f v % (M 3 N : ℤ) :=
      (val u).symm.trans ((congrArg Nat.cast eq).trans (val v))
    rcases hf u v mu mv bu bv ce with same | disj
    · subst v
      exact Prod.ext rfl (mu.injective ij)
    · exact (Set.disjoint_left.mp disj ⟨i,rfl⟩ ⟨j,ij.symm⟩).elim
  have image : E.image φ = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨u,i⟩, hu, rfl⟩ := mem_image.mp hz
      have lt : (c u : ℤ) < (M0 : ℤ) := by rw [val]; exact Int.emod_lt_of_pos _ pos
      refine mem_product.mpr ⟨mem_range.mpr ?_,
        mem_range.mpr ((choices_spec (mem_product.mp hu).1).2 i)⟩
      exact_mod_cast lt
    · rw [card_image_of_injOn inj]
      unfold E A
      rw [card_product, card_product, card_range, card_range, card_univ, Fintype.card_fin,
          choices_card, pal, mul_comm ((N-1).choose 2)]
      have h := Nat.add_one_mul_choose_eq (N-1) 2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h
      exact le_of_eq h
  let w (p : ℕ × ℕ) : ℤ := charge 2 p.1 * (if p.2 < s then -2 else 1)
  have total : ∑ p ∈ A, w p = 0 := by
    unfold A w
    rw [sum_product_right]
    apply sum_eq_zero
    intro x _
    dsimp only
    rw [← Finset.sum_mul (range M0) (fun i : ℕ => charge 2 (i:ℤ)) (if x < s then -2 else 1), charge_sum (by decide : 1 < 2) (show 2 ∣ M0 from hd), zero_mul]
  rw [← image, sum_image inj] at total
  unfold E at total
  rw [sum_product] at total
  refine Eq.trans ?_ total
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  change charge 2 (f u) * _ = charge 2 (c u) * _
  rw [val]
  unfold charge
  rw [Int.emod_emod_of_dvd _ (show ((2:ℕ):ℤ) ∣ (M0:ℤ) by exact_mod_cast hd)]

def regular (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (u : Fin 3 → ℕ) : ℤ :=
  if s ≤ u 0 then g (fun i => u i % 2) else 0

def ordinary (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (n : ℕ) : ℤ :=
  ∑ u ∈ choices 3 n, regular s g u

def rule (s : ℕ) (f g : (Fin 3 → ℕ) → ℤ) : Prop :=
  ∀ u, StrictMono u → s ≤ u 0 → charge 2 (f u) = g (fun i => u i % 2)

theorem admissible_palette {N : ℕ} (hn : N % 12 = 6 ∨ N % 12 = 9) :
    2 ∣ M 3 N := by
  have eq : M 3 N = (N-1).choose 2 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using palette 2 (N-1)
  rw [eq, Nat.choose_two_right]
  have four : 4 ∣ (N-1)*(N-1-1) := by
    rcases hn with h | h
    · exact dvd_mul_of_dvd_right (by omega) _
    · exact dvd_mul_of_dvd_left (by omega) _
  omega

end MO390539.Bulk

/-!
# A quantitative obstruction for parity predictions

Source: Ronald Watro, https://mathoverflow.net/questions/390539.
Supplementary proof by @thesky1231 with OpenAI Codex (gpt-6.3-astra).

Consider the triples gained in growing from 12q+6 to 12q+9 vertices.
Every predictor using the parities of the ordered inputs makes at
least 3q+1 mistakes here. A version with a finite exceptional prefix
also appears below. Labels on all triples meeting that prefix are free.
-/
namespace MO390539.Quantitative
open OMA.S_mo_390539 MO390539.Star MO390539.Bulk Finset fwdDiff

def batch (s n : ℕ) : Finset (Fin 3 → ℕ) :=
  ((choices 3 (n+3)) \ (choices 3 n)).filter fun u => s ≤ u 0

theorem choices_subset {r n m : ℕ} (hle : n ≤ m) : choices r n ⊆ choices r m := by
  intro u hu
  obtain ⟨h,b⟩ := choices_spec hu
  exact mem_of_spec u h fun i => (b i).trans_le hle

theorem mem_batch {s n : ℕ} {u : Fin 3 → ℕ} :
    u ∈ batch s n ↔ StrictMono u ∧ s ≤ u 0 ∧ n ≤ u 2 ∧ u 2 < n+3 := by
  simp only [batch, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨h,ne⟩,lo⟩
    obtain ⟨mu,b⟩ := choices_spec h
    refine ⟨mu,lo,le_of_not_gt fun lt => ne ?_,b 2⟩
    exact mem_of_spec u mu (fun i => (mu.monotone (Fin.le_last i)).trans_lt lt)
  · rintro ⟨mu,lo,mid,hi⟩
    exact ⟨⟨mem_of_spec u mu (fun i => (mu.monotone (Fin.le_last i)).trans_lt hi),
      fun hn => (not_lt.mpr mid) ((choices_spec hn).2 2)⟩,lo⟩

theorem batch_card (s n : ℕ) :
    (batch s (n+s)).card = (n+3).choose 3 - n.choose 3 := by
  let shift := fun (u : Fin 3 → ℕ) (i : Fin 3) => u i + s
  have inj : Function.Injective shift := by
    intro u v e
    funext i
    exact Nat.add_right_cancel (congrFun e i)
  have eq : batch s (n+s) = (batch 0 n).image shift := by
    ext u
    rw [mem_image,mem_batch]
    constructor
    · rintro ⟨mu,low,mid,high⟩
      have le (i : Fin 3) : s ≤ u i := low.trans (mu.monotone (Fin.zero_le _))
      refine ⟨(fun i => u i - s), mem_batch.mpr ⟨?_,Nat.zero_le _, by omega, by omega⟩, ?_⟩
      · intro i j hij
        dsimp
        have := mu hij
        have := le i
        omega
      · exact funext fun i => Nat.sub_add_cancel (le i)
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨mv,_,mid,high⟩ := mem_batch.mp hv
      unfold shift
      exact ⟨fun i j h => Nat.add_lt_add_right (mv h) _,by omega,by omega,by omega⟩
  have clear : batch 0 n = (choices 3 (n+3)) \ (choices 3 n) := by
    ext u
    simp [batch]
  rw [eq, card_image_of_injective _ inj, clear, card_sdiff_of_subset
    (choices_subset (by omega)), choices_card, choices_card]

theorem batch_even (s m : ℕ) (hm : m % 2 = 1) :
    2 ∣ (batch s (2*m+s)).card := by
  rw [batch_card]
  have e : (2*m+3).choose 3 - (2*m).choose 3 =
      (2*m+2).choose 2 + (2*m+1).choose 2 + (2*m).choose 2 := by
    rw [Nat.choose_succ_succ (2*m+2) 2, Nat.choose_succ_succ (2*m+1) 2,
      Nat.choose_succ_succ (2*m) 2]
    norm_num [Nat.succ_eq_add_one]
    omega
  rw [e, Nat.choose_succ_succ (2*m+1) 1, Nat.choose_succ_succ (2*m) 1]
  simp only [Nat.choose_one_right]
  have p : (2*m).choose 2 = (2*m-1)*m := by
    rw [Nat.choose_two_right, show 2*m*(2*m-1) = (2*m-1)*m*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have odd : ((2*m-1)*m) % 2 = 1 := by
    rw [Nat.mul_mod, hm]
    omega
  omega

def jump (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (m : ℕ) :=
  ordinary s g (2*m+s+3) - ordinary s g (2*m+s)

theorem jump_eq (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (m : ℕ) :
    jump s g m = ∑ u ∈ batch s (2*m+s), g (fun i => u i % 2) := by
  unfold jump ordinary batch
  rw [← sum_sdiff_eq_sub (choices_subset (by omega : 2*m+s ≤ 2*m+s+3)), sum_filter]
  rfl

theorem jump_degree (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) :
    Δ_[1] ^[3] (jump s g) = 0 := by
  let w := fun i (u : Fin 2 → ℕ) => regular s g (Fin.snoc u (s+i))
  let h := fun i (m : ℕ) => ∑ u ∈ choices 2 (2*m+(s+i)), w i u
  have diff : jump s g = ∑ i ∈ range 3, h i := by
    funext m
    have e := sum_range_sub (fun i => ordinary s g (2*m+s+i)) 3
    simp only [add_zero] at e
    unfold jump
    rw [← e, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    unfold ordinary h w
    rw [← add_assoc, choices_diff, add_assoc]
    refine sum_congr rfl fun u _ => ?_
    unfold regular
    have eq :
        (fun j => (Fin.snoc (α := fun _ => ℕ) u (2*m+(s+i))) j % 2) =
        (fun j => (Fin.snoc (α := fun _ => ℕ) u (s+i)) j % 2) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Nat.mul_add_mod]
      | cast j => simp
    rw [eq]
    rfl
  rw [diff,fwdDiff_iter_finsetSum]
  refine sum_eq_zero fun i _ => ?_
  unfold h
  apply periodic_sum (w i) s _ (s+i) (by omega)
  intro u v hv
  have eq : (fun j => (Fin.snoc (α := fun _ => ℕ) u (s+i)) j % 2) =
      (fun j => (Fin.snoc (α := fun _ => ℕ) v (s+i)) j % 2) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast j =>
      simp only [Fin.snoc_castSucc]
      rcases hv j with e | ⟨_,_,e⟩
      · rw [e]
      · exact e
  unfold w regular
  rw [eq]
  change (if s ≤ u 0 then _ else _) = (if s ≤ v 0 then _ else _)
  rcases hv 0 with e | ⟨le,le',_⟩
  · rw [e]
  · rw [if_pos le,if_pos le']

theorem quadratic_newton (F : ℕ → ℤ) (h : Δ_[1] ^[3] F = 0) :
    ∀ m, F m = F 0 + (m : ℤ) * Δ_[1] F 0 + (m.choose 2 : ℤ) * Δ_[1] (Δ_[1] F) 0 := by
  have same (m : ℕ) : Δ_[1] (Δ_[1] F) m = Δ_[1] (Δ_[1] F) 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have eq : Δ_[1] (Δ_[1] F) (m+1) - Δ_[1] (Δ_[1] F) m = 0 := congrFun h m
      exact (sub_eq_zero.mp eq).trans ih
  have first (m : ℕ) : Δ_[1] F m = Δ_[1] F 0 + (m:ℤ) * Δ_[1] (Δ_[1] F) 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have eq : Δ_[1] F (m+1)-Δ_[1] F m = Δ_[1] (Δ_[1] F) 0 := same m
      push_cast
      linarith
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have eq : F (m+1)-F m = Δ_[1] F 0 + (m:ℤ) * Δ_[1] (Δ_[1] F) 0 := first m
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
    push_cast
    linarith

theorem jump_congr (s m : ℕ) (hm : m % 2 = 1) (g : (Fin 3 → ℕ) → ℤ) :
    (m : ℤ) ∣ jump s g m - jump s g 0 := by
  rw [quadratic_newton _ (jump_degree s g) m]
  have eq : m.choose 2 = m * ((m-1)/2) := by
    rw [Nat.choose_two_right]
    have e : m-1 = ((m-1)/2)*2 := by omega
    conv_lhs => rw [e, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [eq, Nat.cast_mul]
  generalize jump s g 0 = z
  generalize Δ_[1] (jump s g) 0 = u
  generalize Δ_[1] (Δ_[1] (jump s g)) 0 = v
  refine ⟨u + (((m-1)/2 : ℕ) : ℤ)*v, ?_⟩
  ring

theorem jump_large (s m : ℕ) (hm : m % 2 = 1) (g : (Fin 3 → ℕ) → ℤ)
    (hg : ∀ a, |g a|=1) : (m:ℤ)-1 ≤ |jump s g m| := by
  have base : |jump s g 0| = 1 := by
    have hc : (batch s (2*0+s)).card = 1 := by
      rw [batch_card]
      decide
    obtain ⟨a,h⟩ := card_eq_one.mp hc
    rw [jump_eq, h, sum_singleton]
    exact hg _
  have even : 2 ∣ jump s g m := by
    have dv := batch_even s m hm
    rw [jump_eq]
    let U := batch s (2*m+s)
    have dh : (2:ℤ) ∣ ∑ u ∈ U, (g (fun i => u i % 2)-1) := by
      apply Finset.dvd_sum
      intro u _
      have hh := hg (fun i => u i % 2)
      rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hh
      omega
    rw [sum_sub_distrib] at dh
    have dz : (2:ℤ) ∣ ∑ _u ∈ U, (1:ℤ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast dv
    exact (dvd_sub_left dz).mp dh
  have non : 0 < |jump s g m - jump s g 0| := by
    apply abs_pos.mpr
    have hb := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp base
    omega
  have lb := Int.le_of_dvd non ((dvd_abs _ _).mpr (jump_congr s m hm g))
  linarith [abs_sub (jump s g m) (jump s g 0)]

def actualWeight (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (u : Fin 3 → ℕ) : ℤ :=
  if s ≤ u 0 then g u else 0

def remainder (s : ℕ) (f g : (Fin 3 → ℕ) → ℤ) (u : Fin 3 → ℕ) : ℤ :=
  incidence s f u - 3 * actualWeight s g u

def actual (s : ℕ) (g : (Fin 3 → ℕ) → ℤ) (n : ℕ) : ℤ :=
  ∑ u ∈ choices 3 n, actualWeight s g u

def correction (s : ℕ) (f g : (Fin 3 → ℕ) → ℤ) (n : ℕ) : ℤ :=
  ∑ u ∈ choices 3 n, remainder s f g u

theorem total_actual_eq {N s : ℕ} (f g : (Fin 3 → ℕ) → ℤ)
    (hN : 3 ≤ N) (hd : 2 ∣ M 3 N) (hf : IsColoring 3 N f) :
    correction s f g N = -3 * actual s g N := by
  unfold correction remainder actual
  rw [sum_sub_distrib, ← mul_sum, incidence_zero f hN hd hf]
  ring

theorem remainder_new {s n : ℕ} {f g : (Fin 3 → ℕ) → ℤ} (h : ∀ u, StrictMono u → s ≤ u 0 → charge 2 (f u) = g u)
    (hn : s ≤ n) (u : Fin 2 → ℕ) (hu : u ∈ choices 2 n) :
    remainder s f g (Fin.snoc u n) =
      if u 1 < s then -3 * charge 2 (f (Fin.snoc u n)) else 0 := by
  let a : Fin 3 → ℕ := Fin.snoc u n
  have mem : a ∈ choices 3 (n+1) := by
    rw [choices_add]
    exact mem_union_left _ (mem_image_of_mem _ hu)
  have mono := (choices_spec mem).1
  have lt : u 0 < u 1 := (choices_spec hu).1 (by decide : (0:Fin 2)<1)
  have e0 : a 0 = u 0 := Fin.snoc_castSucc _ _ (0 : Fin 2)
  have e1 : a 1 = u 1 := Fin.snoc_castSucc _ _ (1 : Fin 2)
  have e2 : a 2 = n := Fin.snoc_last _ _
  change remainder s f g a = if u 1 < s then -3 * charge 2 (f a) else 0
  unfold remainder incidence actualWeight
  rw [Fin.sum_univ_three, e0, e1, e2, if_neg (not_lt.mpr hn)]
  by_cases h0 : s ≤ u 0
  · have eq := h a mono (e0.symm ▸ h0)
    rw [if_pos h0, if_neg (not_lt.mpr h0), if_neg (by omega : ¬ u 1 < s), eq, if_neg (by omega : ¬ u 1 < s)]
    ring
  · rw [if_neg h0, if_pos (by omega : u 0 < s)]
    split <;> ring

theorem correction_step {s n : ℕ} {f g : (Fin 3 → ℕ) → ℤ} (h : ∀ u, StrictMono u → s ≤ u 0 → charge 2 (f u) = g u)
    (hn : s ≤ n) :
    |correction s f g (n+1) - correction s f g n| ≤ (s.choose 2 : ℤ)*3 := by
  unfold correction
  rw [choices_diff]
  have sub : choices 2 s ⊆ choices 2 n := by
    intro u hu
    obtain ⟨mono, lt⟩ := choices_spec hu
    exact mem_of_spec u mono fun i => (lt i).trans_le hn
  rw [← sum_subset sub]
  · apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _u ∈ choices 2 s, (3 : ℤ) := by
        apply sum_le_sum
        intro u hu
        rw [remainder_new h hn u (sub hu)]
        unfold charge
        split_ifs <;> norm_num
      _ = _ := by simp [choices_card]
  · intro u hu hnu
    rw [remainder_new h hn u hu, if_neg]
    intro lt
    apply hnu
    refine mem_of_spec u (choices_spec hu).1 ?_
    intro i
    exact ((choices_spec hu).1.monotone (Fin.le_last i)).trans_lt lt

theorem correction_jump {s n : ℕ} {f g : (Fin 3 → ℕ) → ℤ} (h : ∀ u, StrictMono u → s ≤ u 0 → charge 2 (f u) = g u)
    (hn : s ≤ n) (r : ℕ) :
    |correction s f g (n+r) - correction s f g n| ≤ (r : ℤ) * ((s.choose 2 : ℤ)*3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc]
    apply le_trans (abs_sub_le _ (correction s f g (n+r)) _)
    push_cast
    linarith [correction_step h (by omega : s ≤ n+r)]

theorem actual_bound {s n r : ℕ} {f g : (Fin 3 → ℕ) → ℤ} (h : ∀ u, StrictMono u → s ≤ u 0 → charge 2 (f u) = g u)
    (hn : s ≤ n) (lo : correction s f g n = -3 * actual s g n)
    (hi : correction s f g (n+r) = -3 * actual s g (n+r)) :
    |actual s g (n+r) - actual s g n| ≤ (r : ℤ) * (s.choose 2 : ℤ) := by
  have b := correction_jump h hn r
  rw [lo, hi, ← mul_sub, abs_mul] at b
  norm_num at b
  linarith

def mistakes (s n : ℕ) (f g : (Fin 3 → ℕ) → ℤ) : ℕ :=
  ((batch s n).filter fun u => g (fun i => u i % 2) ≠ charge 2 (f u)).card

theorem distance (s n : ℕ) (f g : (Fin 3 → ℕ) → ℤ) (hg : ∀ a, |g a|=1) :
    |(∑ u ∈ batch s n, g (fun i => u i % 2)) -
      ∑ u ∈ batch s n, charge 2 (f u)| ≤ 2 * (mistakes s n f g : ℤ) := by
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  let bad (u : Fin 3 → ℕ) := g (fun i => u i % 2) ≠ charge 2 (f u)
  have c : (mistakes s n f g : ℤ) = ∑ u ∈ batch s n, if bad u then (1:ℤ) else 0 := by
    rw [sum_boole]
    rfl
  rw [c, mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases h : bad u
  · rw [if_pos h, mul_one]
    have h1 := hg (fun i => u i % 2)
    have h2 : |charge 2 (f u)| = 1 := by unfold charge; split <;> norm_num
    exact (abs_sub _ _).trans (by rw [h1,h2]; norm_num)
  · rw [if_neg h, mul_zero, not_ne_iff.mp h, sub_self, abs_zero]

/-- Quantitative estimate with an exceptional prefix. Take s a multiple
of four and n = 12q+6 ≥ s, so m=(n-s)/2 is odd. -/
theorem prefix_bound {s n m : ℕ} (f g : (Fin 3 → ℕ) → ℤ)
    (hg : ∀ a, |g a|=1) (hn : n % 12 = 6) (e : n = 2*m+s) (hm : m%2=1)
    (f0 : IsColoring 3 n f) (f1 : IsColoring 3 (n+3) f) :
    m ≤ 2 * mistakes s n f g + 3 * s.choose 2 + 1 := by
  let w := fun u => charge 2 (f u)
  have bd : |∑ u ∈ batch s n, w u| ≤ 3 * (s.choose 2 : ℤ) := by
    have low := total_actual_eq (s := s) f w (by omega : 3 ≤ n)
      (admissible_palette (Or.inl hn)) f0
    have high := total_actual_eq (s := s) f w (by omega : 3 ≤ n+3)
      (admissible_palette (by omega)) f1
    have b := actual_bound (fun _ _ _ => rfl) (by omega : s ≤ n) low high
    unfold batch
    rw [sum_filter]
    unfold actual actualWeight at b
    rw [← sum_sdiff_eq_sub (choices_subset (by omega : n ≤ n+3))] at b
    exact b
  have big := jump_large s m hm g hg
  rw [jump_eq, ← e] at big
  have d := distance s n f g hg
  have le := abs_sub_le (∑ u ∈ batch s n, g (fun i => u i % 2))
    (∑ u ∈ batch s n, w u) 0
  rw [sub_zero,sub_zero] at le
  unfold w at le bd
  omega

theorem at_least (q : ℕ) (f g : (Fin 3 → ℕ) → ℤ)
    (hg : ∀ a, |g a|=1)
    (f0 : IsColoring 3 (12*q+6) f) (f1 : IsColoring 3 (12*q+9) f) :
    3*q+1 ≤ mistakes 0 (12*q+6) f g := by
  have b := prefix_bound (s := 0) (m := 6*q+3) f g hg (by omega) (by omega)
    (by omega) f0 f1
  norm_num at b
  omega

/-- The layers in this sum are pairwise disjoint. Each accounts for
new triples whose last entry lies in [12q+6,12q+9). -/
theorem total_mistakes (T : ℕ) (f g : (Fin 3 → ℕ) → ℤ) (hg : ∀ a, |g a|=1)
    (h : ∀ N, 0 < N → 3 ∣ N → IsColoring 3 N f) :
    3*T*T ≤ 2 * (∑ q ∈ range T, mistakes 0 (12*q+6) f g) + T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have b := at_least T f g hg (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    rw [sum_range_succ]
    nlinarith

end MO390539.Quantitative

namespace MO390539.Bulk
open OMA.S_mo_390539 MO390539.Star MO390539.Quantitative Finset

theorem no_tail_rule (s : ℕ) (f g : (Fin 3 → ℕ) → ℤ)
    (h : rule s f g) :
    ¬ (∀ N : ℕ, 0 < N → 3 ∣ N → IsColoring 3 N f) := by
  intro col
  let S := 4*s
  let q := S + S.choose 2
  let n := 12*q+6
  let m := 6*q+3-2*s
  let G := fun a => if g a = 1 then (1 : ℤ) else -1
  have signs (a) : |G a| = 1 := by unfold G; split <;> norm_num
  have calc_m : n = 2*m+S := by unfold n m q S; omega
  have odd : m%2=1 := by unfold m q S; omega
  have bd := prefix_bound (s := S) f G signs (by unfold n; omega : n%12=6) calc_m odd
    (col n (by unfold n; omega) (by unfold n; omega))
    (col (n+3) (by omega) (by omega))
  have exact_prediction : mistakes S n f G = 0 := by
    unfold mistakes
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨mem, bad⟩ := mem_filter.mp hu
    obtain ⟨mono,lo,_,_⟩ := mem_batch.mp mem
    have matchG := h u mono ((by unfold S; omega : s ≤ S).trans lo)
    apply bad
    unfold G
    rw [← matchG]
    unfold charge
    split <;> norm_num
  rw [exact_prediction] at bd
  unfold m q S at bd
  omega

/-- Increasing tuples in one feature class are linked by legal steps of two.
For comparable tuples increase the last coordinate still below its target. -/
private theorem move_up {s : ℕ} (p : (Fin 3 → ℕ) → Prop)
    (fixed : ∀ (u : Fin 3 → ℕ) (i : Fin 3),
      let v := Function.update u i (u i+2)
      StrictMono u → StrictMono v → s ≤ u 0 → (p u ↔ p v))
    (x y : Fin 3 → ℕ) (hx : StrictMono x) (hy : StrictMono y) (xs : s ≤ x 0)
    (le : ∀ i, x i ≤ y i)
    (agree : ∀ i, x i % 2 = y i % 2) :
    p x ↔ p y := by
  generalize em : (∑ i, (y i - x i)) = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hxy : x = y
    · rw [hxy]
    have diff : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    let S := univ.filter (fun i => x i ≠ y i)
    have ne : S.Nonempty := by simpa [S, Finset.Nonempty] using diff
    let i := S.max' ne
    have hi : x i ≠ y i := (mem_filter.mp (S.max'_mem ne)).2
    have rem := agree i
    have dvd : 2 ∣ y i - x i := (Nat.modEq_iff_dvd' (le i)).mp rem
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne (le i) hi)) dvd
    have room : x i + 2 ≤ y i := by omega
    let z := Function.update x i (x i+2)
    have zi : z i = x i + 2 := by simp [z]
    have zj {j : Fin 3} (hj : j ≠ i) : z j = x j := Function.update_of_ne hj _ _
    have between (j : Fin 3) : x j ≤ z j ∧ z j ≤ y j := by
      by_cases h : j = i
      · subst j
        rw [zi]
        exact ⟨Nat.le_add_right _ _, room⟩
      · rw [zj h]
        exact ⟨le_rfl, le j⟩
    have mono : StrictMono z := by
      intro r s hrs
      by_cases h : r = i
      · subst r
        have eq : x s = y s := by
          by_contra hn
          exact (not_le.mpr hrs) (S.le_max' s (mem_filter.mpr ⟨mem_univ _, hn⟩))
        exact (between i).2.trans_lt ((hy hrs).trans_le
          (eq ▸ (between s).1 : y s ≤ z s))
      · rw [zj h]
        exact (hx hrs).trans_le (between s).1
    have step : p x ↔ p z :=
      fixed x i hx mono xs
    have smaller : (∑ j, (y j - z j)) < m := by
      rw [← em]
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.sub_le_sub_left (between j).1 _
      · refine ⟨i, mem_univ _, ?_⟩
        rw [zi]
        omega
    refine step.trans (ih _ smaller z mono (xs.trans (between 0).1) (fun j => (between j).2) ?_ rfl)
    intro j
    by_cases h : j = i
    · subst j
      rw [zi]
      simpa using rem
    · rw [zj h]
      exact agree j

/-- There are parity-changing length-two steps even arbitrarily far
out where no coordinate is allowed to use an exceptional small vertex. -/
theorem tail_jump (s : ℕ) (f : (Fin 3 → ℕ) → ℤ)
    (col : ∀ N : ℕ, 0 < N → 3 ∣ N → IsColoring 3 N f) :
    ∃ (u : Fin 3 → ℕ) (i : Fin 3),
      let v := Function.update u i (u i + 2)
      StrictMono u ∧ StrictMono v ∧ s ≤ u 0 ∧ f u % 2 ≠ f v % 2 := by
  classical
  by_contra none
  let p := fun u : Fin 3 → ℕ => f u % 2 = 0
  have fixed : ∀ (u : Fin 3 → ℕ) (i : Fin 3),
      let v := Function.update u i (u i+2)
      StrictMono u → StrictMono v → s ≤ u 0 → (p u ↔ p v) := by
    intro u i v hu hv lo
    have eq : f u % 2 = f v % 2 := by
      by_contra ne
      exact none ⟨u,i,hu,hv,lo,ne⟩
    unfold p
    rw [eq]
  let q := fun a : Fin 3 → ℕ =>
    ∃ v : Fin 3 → ℕ, StrictMono v ∧ s ≤ v 0 ∧ p v ∧ (fun i => v i % 2) = a
  let g := fun a => if q a then (1:ℤ) else -1
  apply no_tail_rule s f g _ col
  intro u hu lo
  have eq : p u ↔ q (fun i => u i % 2) := by
    constructor
    · exact fun h => ⟨u,hu,lo,h,rfl⟩
    rintro ⟨v,hv,lv,pv,e⟩
    let w := fun j => min (u j) (v j)
    have hw : StrictMono w := by
      intro i j h
      exact lt_min ((min_le_left _ _).trans_lt (hu h)) ((min_le_right _ _).trans_lt (hv h))
    have low : s ≤ w 0 := le_min lo lv
    have wu : p w ↔ p u := by
      refine move_up p fixed w u hw hu low (fun i => min_le_left _ _) ?_
      intro i
      unfold w
      rcases le_total (u i) (v i) with lt | lt
      · rw [min_eq_left lt]
      · rw [min_eq_right lt]
        exact congrFun e i
    have wv : p w ↔ p v := by
      refine move_up p fixed w v hw hv low (fun i => min_le_right _ _) ?_
      intro i
      unfold w
      rcases le_total (u i) (v i) with lt | lt
      · rw [min_eq_left lt]
        exact (congrFun e i).symm
      · rw [min_eq_right lt]
    exact wu.mp (wv.mpr pv)
  unfold g charge
  change (if p u then (2:ℤ) else 0) - 1 =
    if q (fun i => u i % 2) then (1:ℤ) else -1
  by_cases h : p u
  · rw [if_pos h, if_pos (eq.mp h)]
    norm_num
  · rw [if_neg h, if_neg (mt eq.mpr h)]
    norm_num

/-- The remaining labels cannot even agree modulo 2 with one integer
polynomial on all triples above an arbitrary threshold. -/
theorem no_eventual_polynomial (s : ℕ) (f : (Fin 3 → ℕ) → ℤ)
    (p : MvPolynomial (Fin 3) ℤ)
    (hf : ∀ u, StrictMono u → s ≤ u 0 →
      f u ≡ MvPolynomial.eval (fun i => (u i : ℤ)) p [ZMOD 2]) :
    ¬ (∀ N : ℕ, 0 < N → 3 ∣ N → IsColoring 3 N f) := by
  intro col
  obtain ⟨u,i,hu,hv,lo,ne⟩ := tail_jump s f col
  let v := Function.update u i (u i+2)
  have low : s ≤ v 0 := by
    by_cases hi : (0 : Fin 3) = i
    · subst i
      simp only [v, Function.update_self]
      omega
    · simpa [v, hi] using lo
  have ep : MvPolynomial.eval (fun j => (u j : ℤ)) p ≡
      MvPolynomial.eval (fun j => (v j : ℤ)) p [ZMOD 2] := by
    clear hf
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add a b ha hb => simpa only [map_add] using ha.add hb
    | mul_X a j ha =>
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      apply ha.mul
      by_cases eq : j = i
      · subst j
        simp only [v, Function.update_self, Int.ModEq]
        omega
      · simp [v, eq, Int.ModEq]
  exact ne ((hf u hu lo).trans (ep.trans (hf v hv low).symm))

end MO390539.Bulk
