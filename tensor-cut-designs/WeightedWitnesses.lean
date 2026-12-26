import BalancedSpectrum
import WeightedShape

/-!
# Witnesses in the weighted Johnson dimension spectrum

The multipliers in this file act on squared scores. For ordinary lengths
one may use their nonnegative square roots. The two layers 0 and m fix
the total parameter mass on 2m indices. A third layer of size 2m−d+1
forces at least d positive parameters.
-/

noncomputable section
namespace JohnsonMix.Weighted
open Finset
variable {L m d : ℕ}

def probe (m d : ℕ) := 2*m-d+1

def layers (m d : ℕ) : Finset ℕ := {0,m,probe m d}

def edgeWeight (L : ℕ) (B : ℝ) := B/((L:ℝ)^2-((L:ℝ)-1)*B)

def probeWeight (m d : ℕ) :=
  let t := ((2*m:ℕ):ℝ)-2*(probe m d:ℝ)
  4/((t-2)^2+8*t/d)

def forces (m d : ℕ) (s : ℕ) : ℝ :=
  if s=0 then edgeWeight (2*m) 4 else if s=m then 1 else probeWeight m d

def pairWeights (m : ℕ) (s : ℕ) : ℝ :=
  if s=0 then edgeWeight (2*m) 2 else 1

lemma probe_inside (_hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) :
    0 < probe m d ∧ probe m d < m := by unfold probe; omega

lemma endpoint_pos {B : ℝ} (h : 4 ≤ L) (_pos : 0 < B) (bound : B ≤ 4) :
    0 < (L:ℝ)^2-((L:ℝ)-1)*B := by
  have hl : (4:ℝ) ≤ L := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ (L:ℝ)-1 by linarith)]

lemma probe_den_pos (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) :
    let t := ((2*m:ℕ):ℝ)-2*(probe m d:ℝ)
    0 < (t-2)^2+8*t/d := by
  have pn : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pk : (probe m d:ℝ)< m := by exact_mod_cast (probe_inside hm low high).2
  have pt : 0 < ((2*m:ℕ):ℝ)-2*(probe m d:ℝ) := by push_cast; linarith
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

theorem forces_pos (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) (s : ℕ) :
    0 < forces m d s := by
  unfold forces
  split
  · exact div_pos (by norm_num) (endpoint_pos (by omega) (by norm_num) le_rfl)
  split
  · norm_num
  · exact div_pos (by norm_num) (probe_den_pos hm low high)

theorem probe_constraint (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m)
    {b : Fin (2*m) → ℝ} (mass : (∑ i,b i)=4)
    {S : Finset (Fin (2*m))} (hs : S.card=probe m d) :
    4 ≤ probeWeight m d * Balanced.score b S ↔ 4/(d:ℝ) ≤ ∑ i∈S,b i := by
  let t := ((2*m:ℕ):ℝ)-2*(probe m d:ℝ)
  have pn : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pk : (probe m d:ℝ) < m := by exact_mod_cast (probe_inside hm low high).2
  have pt : 0 < t := by unfold t; push_cast; linarith
  have den : 0 < (t-2)^2 + 8*t/d := probe_den_pos hm low high
  rw [Balanced.score_four mass,hs]
  change 4 ≤ 4/((t-2)^2+8*t/d) * ((t-2)^2+2*t*(∑ i∈S,b i)) ↔ _
  rw [div_mul_eq_mul_div,le_div_iff₀ den]
  rw [← mul_le_mul_iff_right₀ (show 0<8*t by positivity) (b:=4/(d:ℝ)) (c:=∑ i∈S,b i)]
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith

theorem probe_lower (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m)
    {b : Fin (2*m) → ℝ} (mass : (∑ i,b i)=4) (ps : (Balanced.gram b).PosSemidef)
    (hit : ∀ S : Finset (Fin (2*m)), S.card=probe m d →
      4 ≤ probeWeight m d * Balanced.score b S) :
    d ≤ (Balanced.gram b).rank := by
  have hl : 2 < 2*m := by omega
  have nn := (Balanced.psd_four hl mass).mp ps
  rw [Balanced.rank_four hl mass ps]
  by_contra! small
  have room : (Balanced.support b).card + probe m d ≤ 2*m := by unfold probe; omega
  obtain ⟨S,hs,zero⟩ := Balanced.zero_subset nn room
  have bound := (probe_constraint hm low high mass hs).mp (hit S hs)
  rw [zero] at bound
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  exact (not_le_of_gt (by positivity : (0:ℝ)<4/d)) bound

/-- Equality occurs by distributing the mass 4 equally on any d coordinates. -/
theorem probe_construct (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) :
    ∃ b : Fin (2*m) → ℝ, (∑ i,b i)=4 ∧
      (Balanced.gram b).PosSemidef ∧ (Balanced.gram b).rank=d ∧
      ∀ S : Finset (Fin (2*m)), S.card=probe m d →
        4 ≤ probeWeight m d * Balanced.score b S := by
  obtain ⟨U,mem⟩ := orbit_ne high
  have card := mem_orbit.mp mem
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  let b := fun i => if i∈U then 4/(d:ℝ) else 0
  have pos (i : Fin (2*m)) : 0 ≤ b i := by unfold b; split <;> positivity
  have mass : (∑ i,b i)=4 := by
    unfold b
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,card,
      mul_div_cancel₀ _ pd.ne']
  have hl : 2<2*m := by omega
  have ps := (Balanced.psd_four hl mass).mpr pos
  have supp : Balanced.support b = U := by
    ext i
    by_cases h : i∈U
    · simp [Balanced.support,b,h,show (0:ℝ) < 4/d by positivity]
    · simp [Balanced.support,b,h]
  refine ⟨b,mass,ps,?_,?_⟩
  · rw [Balanced.rank_four hl mass ps,supp,card]
  · intro S hs
    apply (probe_constraint hm low high mass hs).mpr
    obtain ⟨i,hi,ui⟩ : ∃ i∈S, i∈U := by
      by_contra! fail
      have dis : S ⊆ Uᶜ := fun i h => Finset.mem_compl.mpr (fail i h)
      have t := Finset.card_le_card dis
      rw [Finset.card_compl,Fintype.card_fin,card,hs,probe] at t
      omega
    have t := Finset.single_le_sum (f:=b) (fun i _ => pos i) hi
    simpa [b,ui] using t

end JohnsonMix.Weighted
end
noncomputable section
namespace JohnsonMix.Weighted
open Finset
variable {m d : ℕ} {F : Finset ℕ} {w : ℕ → ℝ} {B z : ℝ}

private theorem two_bounds {n y : ℝ} (hn : 4 ≤ n) (pos : 0 < B) (small : B ≤ 4)
    (endbound : z ≤ B/(n^2-(n-1)*B) * (n^2-(n-1)*y)) (balbound : z ≤ y) :
    z ≤ B ∧ (z=B → y=B) := by
  have den : 0 < n^2-(n-1)*B := by
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ n-1 by linarith)]
  rw [div_mul_eq_mul_div,le_div_iff₀ den] at endbound
  have pn : 0 < B*(n-1) := mul_pos pos (by linarith)
  constructor
  · apply le_of_mul_le_mul_right _ (show 0<n^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left balbound pn.le]
  · intro e
    subst z
    apply le_antisymm _ balbound
    apply le_of_mul_le_mul_left _ pn
    linarith

theorem middle_line (m : ℕ) (c : ℝ) :
    line (2*m) m c = ((2*m:ℕ):ℝ)*(1-c) := by
  simp [line,delta]
  ring

theorem edge_line (n : ℕ) (c : ℝ) :
    line n 0 c = (n:ℝ)^2 - ((n:ℝ)-1)*((n:ℝ)*(1-c)) := by
  simp [line,delta]
  ring

/-- The endpoint and middle layer force a unique total mass at equality. -/
theorem control (hm : 2 ≤ m) (valid : Valid (2*m) F) (pos : 0 < B) (small : B ≤ 4)
    (zero : 0∈F) (mid : m∈F) (edge : w 0=edgeWeight (2*m) B) (bal : w m=1)
    {D : ℕ} {p : Fin (2*m) → EuclideanSpace ℝ (Fin D)}
    (hp : IsUnitFamily p) (hit : Meets F w p z) :
    z ≤ B ∧ (z=B → ((2*m:ℕ):ℝ)*(1-correlation p)=B) := by
  have mean := average_bound (by omega : 2 ≤ 2*m) valid hp hit
  have x := mean 0 zero
  have y := mean m mid
  rw [edge,edgeWeight,edge_line] at x
  rw [bal,one_mul,middle_line] at y
  exact two_bounds (by exact_mod_cast (show 4≤2*m by omega)) pos small x y

private theorem endpoint_score (hm : 2 ≤ m) (pos : 0 < B) (small : B ≤ 4)
    {b : Fin (2*m) → ℝ} (mass : (∑ i,b i)=B)
    {S : Finset (Fin (2*m))} (hs : S.card=0) :
    edgeWeight (2*m) B * Balanced.score b S = B := by
  have hS := Finset.card_eq_zero.mp hs
  have den := endpoint_pos (show 4 ≤ 2*m by omega) pos small
  have raw : Balanced.score b S = ((2*m:ℕ):ℝ)^2 - (((2*m:ℕ):ℝ)-1)*B := by
    rw [Balanced.score_row,hs,mass,hS]
    simp
    ring
  rw [raw,edgeWeight,div_mul_cancel₀ _ den.ne']

private theorem middle_score {b : Fin (2*m) → ℝ} (mass : (∑ i,b i)=B)
    {S : Finset (Fin (2*m))} (hs : S.card=m) : Balanced.score b S = B := by
  rw [Balanced.score_row,mass,hs]
  simp

theorem high_matrix (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) :
    ∃ b : Fin (2*m) → ℝ, (Balanced.gram b).PosSemidef ∧
      (Balanced.gram b).rank=d ∧ Balanced.Passes (layers m d) (forces m d) 4 b := by
  obtain ⟨b,mass,ps,rk,probeHit⟩ := probe_construct hm low high
  obtain ⟨pk,km⟩ := probe_inside hm low high
  refine ⟨b,ps,rk,?_⟩
  intro S hs
  simp only [layers,mem_insert,mem_singleton] at hs
  unfold forces
  rcases hs with a|a|a
  · rw [if_pos a,endpoint_score hm (by norm_num) le_rfl mass a]
  · rw [if_neg (by omega),if_pos a,middle_score mass a,one_mul]
  · rw [if_neg (by omega),if_neg (by omega)]
    exact probeHit _ a

theorem two_matrix (hm : 2 ≤ m) :
    ∃ b : Fin (2*m) → ℝ, (Balanced.gram b).PosSemidef ∧
      (Balanced.gram b).rank=2 ∧ Balanced.Passes {0,m} (pairWeights m) 2 b := by
  obtain ⟨b,_,mass,ps,_,rk⟩ := Balanced.one_mass (show 2<2*m by omega)
    (B:=2) (by norm_num) (by norm_num)
  refine ⟨b,ps,rk rfl,?_⟩
  intro S hs
  simp only [mem_insert,mem_singleton] at hs
  unfold pairWeights
  rcases hs with a|a
  · rw [if_pos a,endpoint_score hm (by norm_num) (by norm_num) mass a]
  · rw [if_neg (by omega),middle_score mass a,one_mul]

theorem two_lower (hm : 2 ≤ m) {b : Fin (2*m) → ℝ}
    (ps : (Balanced.gram b).PosSemidef) (mass : (∑ i,b i)=2) :
    2 ≤ (Balanced.gram b).rank := by
  by_cases zero : ∃ i,b i=0
  · obtain ⟨z,hz⟩ := zero
    obtain ⟨nn,_⟩ := (Balanced.psd_iff hz).mp ps
    have ne : (Balanced.support b).Nonempty := by
      by_contra empty
      have e : ∀ i,b i=0 := by
        intro i
        by_contra nz
        exact empty ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (nn i) (Ne.symm nz)⟩⟩
      simp [e] at mass
    have one := Finset.card_pos.mpr ne
    unfold Balanced.support at one
    rw [Balanced.rank_at_zero hz ps,mass,if_pos (by norm_num : (2:ℝ)<4)]
    omega
  · push Not at zero
    have h := Balanced.rank_lower (b:=b) (by omega)
      (fun i _ e => False.elim (zero i e))
    omega

end JohnsonMix.Weighted
end

noncomputable section
namespace JohnsonMix.Weighted
open Finset

variable {m d : ℕ} {F : Finset ℕ} {w : ℕ → ℝ} {B : ℝ}

/-- Convert support conditions on the affine Gram family into an optimum
and a minimum dimension for actual unit vectors. -/
private theorem certify (hm : 2 ≤ m) (valid : Valid (2*m) F)
    (pos : 0 < B) (small : B ≤ 4) (zero : 0∈F) (mid : m∈F)
    (edge : w 0=edgeWeight (2*m) B) (bal : w m=1)
    (make : ∃ b : Fin (2*m) → ℝ, (Balanced.gram b).PosSemidef ∧
      (Balanced.gram b).rank=d ∧ Balanced.Passes F w B b)
    (bound : ∀ b : Fin (2*m) → ℝ, (Balanced.gram b).PosSemidef →
      (∑ i,b i)=B → Balanced.Passes F w B b → d ≤ (Balanced.gram b).rank) :
    IsGreatest (guarantees (2*m) F w) B ∧ IsLeast (attainable (2*m) F w B) d := by
  obtain ⟨b,ps,rk,passes⟩ := make
  obtain ⟨p,eq⟩ := realize ps
  have hp := units eq
  have achieve : Meets F w p B := by
    intro S hs
    rw [score eq]
    exact passes S hs
  have ok : (Balanced.gram b).rank ∈ attainable (2*m) F w B := ⟨p,hp,achieve⟩
  refine ⟨⟨⟨_,p,hp,achieve⟩,?_⟩,⟨rk ▸ ok,?_⟩⟩
  · rintro z ⟨D,q,hq,hit⟩
    exact (control hm valid pos small zero mid edge bal hq hit).1
  · rintro D ⟨q,hq,hit⟩
    have mass := (control hm valid pos small zero mid edge bal hq hit).2 rfl
    have fl := tight_flat (show 2≤2*m by omega) hq hit mid
      (by rw [bal]; norm_num) (by rw [bal,one_mul,middle_line,mass])
    obtain ⟨a,ea,sm⟩ := flat_gram hq fl (by unfold Interior; omega)
    have pa : (Balanced.gram a).PosSemidef := by rw [← ea]; exact Matrix.posSemidef_gram _ _
    have ha : Balanced.Passes F w B a := by
      intro S hs
      have t := hit S hs
      rw [score ea] at t
      exact t
    have lower := bound a pa (sm.trans mass) ha
    rw [← ea] at lower
    exact lower.trans (gram_rank q)

/-- Every d from m+2 to 2m is the least optimal dimension of a
three-layer family with positive weights. The optimal squared value is 4. -/
theorem witness_high (hm : 2 ≤ m) (low : m+2 ≤ d) (high : d ≤ 2*m) :
    Valid (2*m) (layers m d) ∧
    (∀ s ∈ layers m d, 0 < forces m d s) ∧
    IsGreatest (guarantees (2*m) (layers m d) (forces m d)) 4 ∧
    IsLeast (attainable (2*m) (layers m d) (forces m d) 4) d := by
  obtain ⟨pk,km⟩ := probe_inside hm low high
  have valid : Valid (2*m) (layers m d) := by
    intro s hs
    simp only [layers,mem_insert,mem_singleton] at hs
    omega
  refine ⟨valid,fun s _ => forces_pos hm low high s,?_⟩
  apply certify hm valid (by norm_num) le_rfl (by simp [layers]) (by simp [layers])
    (by simp [forces]) (by simp [forces,show m ≠ 0 by omega]) (high_matrix hm low high)
  intro b ps mass passed
  apply probe_lower hm low high mass ps
  intro S hs
  have h := passed S (by simp [layers,hs])
  simpa only [hs,forces,if_neg pk.ne',if_neg km.ne] using h

theorem pairWeights_pos (hm : 2 ≤ m) (s : ℕ) : 0 < pairWeights m s := by
  unfold pairWeights
  split
  · exact div_pos (by norm_num) (endpoint_pos (by omega) (by norm_num) (by norm_num))
  · norm_num

/-- Two layers suffice for least optimal dimension 2 on 2m ≥ 4 points. -/
theorem witness_two (hm : 2 ≤ m) :
    Valid (2*m) {0,m} ∧
    (∀ s ∈ ({0,m} : Finset ℕ), 0 < pairWeights m s) ∧
    IsGreatest (guarantees (2*m) {0,m} (pairWeights m)) 2 ∧
    IsLeast (attainable (2*m) {0,m} (pairWeights m) 2) 2 := by
  have valid : Valid (2*m) {0,m} := by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    omega
  refine ⟨valid,fun s _ => pairWeights_pos hm s,?_⟩
  exact certify hm valid (by norm_num) (by norm_num) (by simp) (by simp)
    (by simp [pairWeights]) (by simp [pairWeights,show m ≠ 0 by omega])
    (two_matrix hm) (fun _ ps mass _ => two_lower hm ps mass)

end JohnsonMix.Weighted
end

#print axioms JohnsonMix.Weighted.witness_high
#print axioms JohnsonMix.Weighted.witness_two
