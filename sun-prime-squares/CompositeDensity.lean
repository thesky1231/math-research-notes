import Density
import SunEvenFile
import SunMixedFile
import OMAReductions.R_oeis_a232898_R1_H1_R1_H2_R1

/-!
# Exceptional composite moduli in the plus-sign problem of A232898

The six upstream files and their hashes are recorded in verify_composites.py.
The even results are due to RoaringRagnar and zianyan233. The odd mixed
and higher prime power results are due to Cameron-Lyons, using ordinarybob.
The only new exceptional-set estimate is for prime squares. Here we
transfer it to every composite modulus, with an exact counting identity.
-/

noncomputable section
open Finset Filter OrderBridge
open OMA.R_oeis_a232898_R1
open OMA.R_oeis_a232898_R1_H1_R1_H2_R1
namespace SunComposites

def Covers (n : ℕ) : Prop :=
  ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n = r

private lemma from_cutoff {n : ℕ}
    (hit : ∃ m : ℕ, 0 < m ∧ 2*m ≤ n^2+6 ∧ ∀ r<n,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k+k)%n = r) : Covers n := by
  obtain ⟨m,_,bound,h⟩ := hit
  intro r hr
  obtain ⟨k,pos,small,eq⟩ := h r hr
  exact ⟨k,pos,by omega,eq⟩

theorem covers_even {n : ℕ} (pos : 0 < n) (par : Even n) : Covers n := by
  by_cases h₂ : ∃ e : ℕ, n = 2^e
  · obtain ⟨e,rfl⟩ := h₂
    exact from_cutoff (pow_two_bound e)
  by_cases h₃ : ∃ e : ℕ, 6 ≤ e ∧ n = 2^e*3
  · obtain ⟨e,large,rfl⟩ := h₃
    exact from_cutoff (three_pow_two_bound e large)
  by_cases h₅ : ∃ e : ℕ, 20 ≤ e ∧ n = 2^e*5
  · obtain ⟨e,large,rfl⟩ := h₅
    exact from_cutoff (five_pow_two_bound e large)
  exact fun r hr => OMA.sunEven n r pos par h₂ h₃ h₅ hr

theorem higher_coverage {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    Covers (p^e) := by
  rcases Nat.even_or_odd p with even|odd
  · exact covers_even (pow_pos hp.pos _) (even.pow_of_ne_zero (by omega))
  intro r hr
  obtain ⟨k,hk,hb,h⟩ := higher hp odd he hr
  exact ⟨k,hk,bound_power hp (by omega) hb,h⟩

theorem powers_iff {p : ℕ} (hp : p.Prime) :
    (∀ e : ℕ, 2 ≤ e → Covers (p^e)) ↔ Full p := by
  constructor
  · exact fun t => t 2 le_rfl
  · intro h e he
    rcases he.eq_or_lt with rfl|heavy
    · exact h
    exact higher_coverage hp heavy

/-- An exception among composite moduli is exactly a bad prime square. -/
theorem composite_exception (n : ℕ) :
    (1 < n ∧ ¬ n.Prime ∧ ¬ Covers n) ↔
      ∃ p : ℕ, p.Prime ∧ ¬ Full p ∧ p^2 = n := by
  constructor
  · rintro ⟨big,comp,bad⟩
    have odd := (Nat.even_or_odd n).resolve_left
      (fun ev => bad (covers_even (by omega) ev))
    by_cases pure : IsPrimePow n
    · obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff n).mp pure
      subst n
      have ge : 2 ≤ e := by
        by_contra! small
        have one : e=1 := by omega
        exact comp (by simpa [one] using hp)
      have two : e=2 := by
        by_contra ne
        exact bad (higher_coverage hp (by omega))
      subst e
      exact ⟨p,hp,bad,rfl⟩
    exfalso
    apply bad
    intro r hr
    obtain ⟨w,hw,short,dvd,right⟩ := SunOdd.all_mixed big odd pure hr
    refine ⟨w,hw,by omega,?_⟩
    simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,right,Nat.mod_eq_of_lt hr]
  · rintro ⟨p,hp,bad,rfl⟩
    exact ⟨by nlinarith [hp.two_le], Nat.Prime.not_prime_pow le_rfl,bad⟩

open scoped Classical in
def badComposite (X : ℕ) := (range (X+1)).filter fun n =>
  1 < n ∧ ¬n.Prime ∧ ¬ Covers n

open scoped Classical in
def allPowers (X : ℕ) := (below X).filter fun p => ∀ e : ℕ, 2 ≤ e → Covers (p^e)

theorem composite_image (X : ℕ) :
    badComposite X = (exceptions (Nat.sqrt X)).image (fun p => p^2) := by
  classical
  ext n
  simp only [badComposite,mem_filter,mem_range,composite_exception,mem_image,
    exceptions,below,Nat.lt_succ_iff,Nat.le_sqrt,pow_two]
  constructor
  · rintro ⟨hn,p,hp,hb,rfl⟩
    exact ⟨p,⟨⟨hn,hp⟩,hb⟩,rfl⟩
  · rintro ⟨p,⟨⟨hn,hp⟩,hb⟩,rfl⟩
    exact ⟨hn,p,hp,hb,rfl⟩

/-- No loss in counting from the composite-modulus transfer. -/
theorem composite_count (X : ℕ) :
    (badComposite X).card = (exceptions (Nat.sqrt X)).card := by
  rw [composite_image]
  apply card_image_of_injective
  intro a b eq
  change a^2 = b^2 at eq
  nlinarith

theorem count_transfer (weil : PairInput) (X : ℕ) :
    (badComposite X).card ≤ 31^4 + (shortOrder (Nat.sqrt X)).card := by
  rw [composite_count]
  exact exceptions_bound weil _

/-- Even on the scale π(√X) the composite exceptions have density zero. -/
theorem composite_density (weil : PairInput) (ord : SparseOrderInput) :
    Tendsto (fun X : ℕ => ((badComposite X).card:ℝ) / Nat.primeCounting (Nat.sqrt X))
      atTop (nhds 0) := by
  have div : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a*a)] with x h
    exact Nat.le_sqrt.mpr h
  simp_rw [composite_count]
  exact (exceptions_density_zero weil ord).comp div

/-- One set of primes of relative density one works simultaneously for
all exponents e ≥ 2. -/
theorem all_powers_density (weil : PairInput) (ord : SparseOrderInput) :
    Tendsto (fun X : ℕ => ((allPowers X).card:ℝ) / Nat.primeCounting X)
      atTop (nhds 1) := by
  classical
  have eq (X) : allPowers X = covered X := by
    unfold allPowers covered
    apply filter_congr
    exact fun p hp => powers_iff (mem_filter.mp hp).2
  simp_rw [eq]
  exact density_one weil ord

end SunComposites
end
