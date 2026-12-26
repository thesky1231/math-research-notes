import A232898

/-!
# Counting exceptional pairs of a multiplier and an upper digit

Every adjacent quotient supplies a line in the (multiplier, upper digit)
plane. Distinct lines intersect at most once. A second-moment estimate
bounds the complement of their union by 5p.
-/
noncomputable section

open Finset ZMod Nat
namespace SquarePlane

lemma outside_union {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    {p : ℕ} (ha : Fintype.card α = p^2) (hp : 0<p)
    (I : Finset ι) (L : ι → Finset α)
    (size : ∀ i ∈ I, (L i).card = p)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i≠j → (L i ∩ L j).card ≤ 1)
    (many : p^2 ≤ 5*I.card)
    (M : Finset α) (outside : ∀ z ∈ M, ∀ i ∈ I, z ∉ L i) :
    M.card ≤ 5*p := by
  let P := univ \ M
  let w := fun (z : α) (i : ι) => if z∈L i then (1:ℕ) else 0
  let r := fun z => ∑ i ∈ I, w z i
  have sum1 : ∑ z ∈ P, r z = I.card*p := by
    unfold r
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ I, p := by
        refine sum_congr rfl fun i hi => ?_
        have sub : L i ⊆ P := by
          intro z hz
          exact mem_sdiff.mpr ⟨mem_univ _,fun h => outside z h i hi hz⟩
        unfold w
        rw [←sum_filter, ← card_eq_sum_ones,show P.filter (·∈L i) = L i by
          ext x
          simp only [mem_filter]
          exact and_iff_right_of_imp (fun h => sub h)]
        exact size i hi
      _ = _ := by rw [sum_const,smul_eq_mul]
  have sum2 : ∑ z ∈ P, r z ^ 2 ≤ I.card * (p+I.card) := by
    unfold r
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ I, (p+I.card) := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_comm]
        calc
          _ ≤ ∑ j ∈ I, ((if j=i then p else 0)+1) := by
            refine sum_le_sum fun j hj => ?_
            have eq (z : α) : w z i * w z j =
                if z∈L i ∩ L j then (1:ℕ) else 0 := by
              simp only [w,mem_inter]; split_ifs <;> grind
            simp_rw [eq]
            rw [← sum_filter,← card_eq_sum_ones]
            have sub : P.filter (·∈L i ∩ L j) ⊆ L i ∩ L j :=
              fun z hz => (mem_filter.mp hz).2
            apply (card_le_card sub).trans
            by_cases same : j=i
            · subst j; rw [inter_self,size _ hi,if_pos rfl];omega
            · rw [if_neg same,zero_add]
              exact cross i hi j hj (Ne.symm same)
          _ = _ := by rw [sum_add_distrib,sum_ite_eq',if_pos hi,← card_eq_sum_ones]
      _ = _ := by rw [sum_const,smul_eq_mul]
  have cauchy := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) r
  simp only [one_mul,one_pow,← card_eq_sum_ones,sum1] at cauchy
  have pos : 0<I.card := by nlinarith
  have left : I.card*p^2 ≤ P.card*(p+I.card) := by
    apply (Nat.le_of_mul_le_mul_left · pos)
    calc
      _ = (I.card*p)^2 := by ring
      _ ≤ P.card * (I.card * (p+I.card)) := cauchy.trans (Nat.mul_le_mul_left P.card sum2)
      _ = _ := by ring
  have add : P.card + M.card = p^2 := by
    unfold P
    rw [card_sdiff_add_card_eq_card (subset_univ _),Finset.card_univ,ha]
  have upper : M.card*I.card ≤ p^3 := by
    have e := congrArg (fun x : ℕ => x*(p+I.card)) add
    nlinarith
  apply (Nat.le_of_mul_le_mul_right · (pow_pos hp 2))
  calc
    _ ≤ M.card * (5*I.card) := Nat.mul_le_mul_left _ many
    _ = 5*(M.card*I.card) := by ring
    _ ≤ 5*p^3 := Nat.mul_le_mul_left _ upper
    _ = _ := by ring

variable {p : ℕ} [Fact p.Prime]

def graph (s d : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.image (fun c : ZMod p => (c,d-s*c))

lemma graph_mem {s d : ZMod p} {z : ZMod p × ZMod p} :
    z∈graph s d ↔ z.2=d-s*z.1 := by
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    rfl
  · intro h
    exact mem_image.mpr ⟨z.1,mem_univ _,Prod.ext rfl h.symm⟩

lemma graph_size (s d : ZMod p) : (graph s d).card = p := by
  unfold graph
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),Finset.card_univ,ZMod.card]

lemma graph_cross {s d t e : ZMod p} (hne : d≠e ∨ s≠t) :
    (graph s d ∩ graph t e).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  rw [mem_inter,graph_mem,graph_mem] at hu hv
  have distinct : s≠t := by
    intro eq
    have de : d=e := by linear_combination -hu.1+hu.2+u.1*eq
    exact hne.elim (fun h => h de) (fun h => h eq)
  have xx : u.1=v.1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (s-t)*(u.1-v.1)=0 by
      linear_combination hu.1-hu.2-hv.1+hv.2)).resolve_left
    exact sub_ne_zero.mpr distinct
  exact Prod.ext xx (by rw [hu.1,hv.1,xx])

def lines (p : ℕ) := Finset.range ((p+1)/2) ×ˢ Ico 1 (p/2)

def slope (p : ℕ) [Fact p.Prime] (d t : ℕ) :=
  (centralBinom d : ZMod p) * (4 + 2/(t:ZMod p))

def uncovered (p : ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p × ZMod p)) \
    (lines p).biUnion (fun i => graph (slope p i.1 i.2) (i.1:ZMod p))

omit [Fact p.Prime] in
lemma in_lines {i : ℕ × ℕ} (hi : i∈lines p) :
    2*i.1 < p ∧ 0 < i.2 ∧ 2*i.2+1 < p := by
  have := mem_product.mp hi
  have := mem_range.mp this.1
  have hl := mem_Ico.mp (mem_product.mp hi).2
  omega

theorem uncovered_bound (hp : 43≤p) : (uncovered p).card ≤ 5*p := by
  apply outside_union (p:=p) (by simp [Fintype.card_prod,ZMod.card,sq]) (by omega)
    (lines p) (fun i => graph (slope p i.1 i.2) (i.1:ZMod p))
  · exact fun _ _ => graph_size _ _
  · rintro ⟨d,t⟩ hi ⟨e,u⟩ hj ne
    have hi' := in_lines hi
    have hj' := in_lines hj
    simp only at hi' hj'
    apply graph_cross
    by_cases de : d=e
    · subst e
      right
      intro eq
      have tn := SquareSigns.nz_cast (p:=p) hi'.2.1 (by omega)
      have un := SquareSigns.nz_cast (p:=p) hj'.2.1 (by omega)
      have two : (2:ZMod p)≠0 := by exact_mod_cast SquareSigns.nz_cast (by decide : 0<2) (by omega : 2<p)
      have eq' := add_left_cancel (mul_left_cancel₀ (SquareSigns.central_unit (p:=p) hi'.1) eq)
      have te : (t:ZMod p)=u := by
        have a := (div_eq_div_iff tn un).mp eq'
        exact (mul_left_cancel₀ two a).symm
      exact ne (by rw [show t=u by
        by_contra h
        exact SquareSigns.cast_neq (by omega : t<p) (by omega : u<p) h te])
    · exact Or.inl (SquareSigns.cast_neq (by omega : d<p) (by omega : e<p) de)
  · rw [lines,card_product,card_range,Nat.card_Ico]
    obtain ⟨h,hh⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [show (p+1)/2=h+1 by omega,show p/2-1=h-1 by omega]
    have ht : h-1+1=h := by omega
    nlinarith
  · intro z hz i hi hin
    exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hi,hin⟩)

lemma missing_uncovered {x : ℕ} (hx : 2*x<p) {y : ZMod p}
    (miss : y ∈ SquareResidues.missing p x) :
    ((centralBinom x:ZMod p),y) ∈ uncovered p := by
  classical
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hit
  obtain ⟨⟨d,t⟩,hi,hline⟩ := mem_biUnion.mp hit
  have hl := in_lines hi
  simp only at hl
  have eq := graph_mem.mp hline
  change y = (d:ZMod p) - slope p d t * centralBinom x at eq
  have tn := SquareSigns.nz_cast (p:=p) hl.2.1 (by omega)
  have ca := SquareSigns.central_unit (p:=p) hl.1
  have cx := SquareSigns.central_unit (p:=p) hx
  have two : (2:ZMod p)≠0 := by exact_mod_cast SquareSigns.nz_cast (by decide : 0<2) (by omega : 2<p)
  have den : y - SquareResidues.pole p x d ≠ 0 := by
    rw [eq,SquareResidues.pole,SquareResidues.A,Nat.cast_mul,slope]
    have same : (d:ZMod p) - (centralBinom d:ZMod p)*(4+2/(t:ZMod p))*centralBinom x -
        ((d:ZMod p)-4*((centralBinom d:ZMod p)*centralBinom x)) =
        -(2/(t:ZMod p))*centralBinom d*centralBinom x := by ring
    rw [same]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two tn)) ca) cx
  have key : SquareResidues.weight p x d / (y-SquareResidues.pole p x d) = (t:ZMod p) := by
    apply (div_eq_iff den).mpr
    rw [eq,SquareResidues.pole,SquareResidues.weight,SquareResidues.A,Nat.cast_mul,slope]
    field_simp
    ring
  apply (mem_filter.mp miss).2
  apply SquareResidues.adjacent_hit (d:=d) hx hl.1
  rw [key,SquareResidues.admissible,ZMod.val_natCast_of_lt (by omega : t<p)]
  exact hl.2

end SquarePlane

end

/-!
Count short repetitions in the low half-block of central binomial values.
For each positive gap d, the recurrence gives a degree-d polynomial equation.
-/
noncomputable section
open Polynomial Finset ZMod
namespace SquarePlane
variable {p : ℕ} [Fact p.Prime]

def upper (p d : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ range d, (C 2 * (C 2 * (X+C (j:ZMod p)) + C 1))
def lower (p d : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ range d, (X+C (j:ZMod p)+C 1)

lemma gap_degree (d : ℕ) : (upper p d - lower p d).natDegree ≤ d := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · unfold upper
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range d, (1:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
        exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
          (max_le (by simp) (by simp)))
      _ = _ := by simp
  · unfold lower
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range d, (1:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        exact (natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
      _ = _ := by simp

lemma gap_nonzero {d : ℕ} (hp : 43≤p) (hd : 0<d) (low : 2*d<p) :
    upper p d - lower p d ≠ 0 := by
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast SquareSigns.nz_cast (by decide : 0<2) (by omega : 2<p)
  have bot : (lower p d).eval (-1) = 0 := by
    rw [lower,eval_prod]
    exact prod_eq_zero (mem_range.mpr hd : 0∈range d) (by simp)
  have top : (upper p d).eval (-1) ≠ 0 := by
    rw [upper,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    have := mem_range.mp hi
    simp only [eval_mul,eval_add,eval_X,eval_C]
    apply mul_ne_zero h2
    by_cases iz : i=0
    · subst i
      norm_num
    rw [show (2:ZMod p)*(-1+(i:ZMod p))+1=↑(2*i-1:ℕ) by
      rw [Nat.cast_sub (by omega)];push_cast;ring]
    exact SquareSigns.nz_cast (by omega) (by omega)
  intro eq
  apply top
  rwa [sub_eq_zero.mp eq]

lemma gap_eval (i d : ℕ) :
    (upper p d).eval (i:ZMod p) * (i.centralBinom : ZMod p) =
      (lower p d).eval (i:ZMod p) * (Nat.centralBinom (i+d):ZMod p) := by
  induction d with
  | zero => simp [upper,lower]
  | succ d ih =>
    have u : upper p (d+1) = upper p d *
        (C 2*(C 2*(X+C (d:ZMod p))+C 1)) := by rw [upper,prod_range_succ,upper]
    have v : lower p (d+1) = lower p d * (X+C (d:ZMod p)+C 1) := by
      rw [lower,prod_range_succ,lower]
    rw [u,v,Nat.add_succ]
    simp only [eval_mul,eval_add,eval_X,eval_C]
    have step := congrArg (fun n : ℕ => (n:ZMod p)) (Nat.succ_mul_centralBinom_succ (i+d))
    push_cast at step
    linear_combination (2*(2*((i:ZMod p)+d)+1))*ih - ((lower p d).eval (i:ZMod p))*step

def collisions (p d : ℕ) := (range ((p+1)/2)).filter fun i =>
  2*(i+d)<p ∧ (i.centralBinom:ZMod p) = Nat.centralBinom (i+d)

lemma collisions_le (hp : 43≤p) {d : ℕ} (hd : 0<d) : (collisions p d).card ≤ d := by
  by_cases low : 2*d<p
  · let f := upper p d - lower p d
    let Z := (collisions p d).image (fun i : ℕ => (i:ZMod p))
    have inj : Set.InjOn (fun i : ℕ => (i:ZMod p)) ↑(collisions p d) := by
      intro i hi j hj eq
      have il := (mem_filter.mp hi).2.1
      have jl := (mem_filter.mp hj).2.1
      by_contra ne
      exact SquareSigns.cast_neq (by omega : i<p) (by omega : j<p) ne eq
    have sub : Z.val ⊆ f.roots := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (show z ∈ Z from hz)
      obtain ⟨ih,eq⟩ := (mem_filter.mp hi).2
      have ev := gap_eval (p:=p) i d
      rw [←eq] at ev
      rw [mem_roots (gap_nonzero hp hd low)]
      unfold IsRoot
      rw [eval_sub,sub_eq_zero]
      exact mul_right_cancel₀ (SquareSigns.central_unit (by omega : 2*i < p)) ev
    have bound := (card_le_degree_of_subset_roots sub).trans (gap_degree d)
    dsimp only [Z] at bound
    rwa [card_image_of_injOn inj] at bound
  · have empty : collisions p d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := (mem_filter.mp hi).2.1
      omega
    rw [empty, card_empty]
    omega

def close (p K : ℕ) := (Ico 1 K).biUnion (collisions p)

lemma close_size (hp : 43≤p) (K : ℕ) : (close p K).card ≤ K^2 := by
  unfold close
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ Ico 1 K, K := by
      exact sum_le_sum fun i hi =>
        (collisions_le hp (mem_Ico.mp hi).1).trans (mem_Ico.mp hi).2.le
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.card_Ico,sq]
      exact Nat.mul_le_mul_right _ (by omega)

end SquarePlane

end

/-!
# Bound the total number of missing classes by splitting short gaps
from separated occurrences within each multiplier.
-/
noncomputable section
open Finset ZMod SquareResidues
namespace SquarePlane
variable {p : ℕ} [Fact p.Prime]

def nearRows (p K : ℕ) [Fact p.Prime] :=
  (close p K).biUnion fun x => (missing p x).image (fun y : ZMod p => x + p*y.val)
def farRows (p K : ℕ) := (omitted (p^2)).filter (fun r => r%p ∉ close p K)

lemma absent_digits {r : ℕ} (hr : r∈omitted (p^2)) :
    2*(r%p)<p ∧ ((r/p:ℕ):ZMod p) ∈ missing p (r%p) ∧ (↑(r/p:ℕ):ZMod p).val = r/p := by
  classical
  have pos : 0<p := (Fact.out : p.Prime).pos
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  have small : r/p < p := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [←pow_two];exact mem_range.mp h1)
  have eq := ZMod.val_natCast_of_lt small
  have neg : ¬ Hit p (r%p) (↑(r/p:ℕ):ZMod p).val := by
    unfold Hit
    rw [eq,Nat.mod_add_div]
    exact h2
  refine ⟨?_,mem_filter.mpr ⟨mem_univ _, neg⟩,eq⟩
  by_contra! bad
  exact neg (high_hit (Nat.mod_lt _ pos) bad _)

lemma row_split (K : ℕ) :
    (omitted (p^2)).card ≤ (nearRows p K).card + (farRows p K).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro r hr
  by_cases near : r%p ∈ close p K
  · obtain ⟨_,hm,e⟩ := absent_digits hr
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨r%p,near,mem_image.mpr ⟨_,hm,by rw [e,Nat.mod_add_div]⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,near⟩)

lemma short_count (hp : 43≤p) (K : ℕ) {R : ℝ} (hr : 0≤R) (hpow : 5*(p:ℝ)^3 ≤ R^4) :
    ((nearRows p K).card:ℝ) ≤ (K:ℝ)^2 * (16*(R+6)) := by
  have b : (nearRows p K).card ≤ ∑ x ∈ close p K, (missing p x).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  calc
    _ ≤ ∑ x ∈ close p K, ((missing p x).card:ℝ) := by exact_mod_cast b
    _ ≤ ∑ _ ∈ close p K, (16*(R+6)) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
      have hl := (mem_filter.mp hd).2.1
      exact prime_square_row (by omega) hr hpow
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast close_size hp K) (by positivity)

lemma forbid_repeat {K i j : ℕ} (hK : 0<K) (hj : 2*j<p)
    (hi : i∉close p K) (lt : i<j) (gap : i/K=j/K)
    (eq : (Nat.centralBinom i:ZMod p)=Nat.centralBinom j) : False := by
  have a := Nat.mod_add_div i K
  have b := Nat.mod_add_div j K
  have c := Nat.mod_lt j hK
  rw [gap] at a
  apply hi
  refine mem_biUnion.mpr ⟨j-i,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lt.le];exact ⟨hj,eq⟩⟩

lemma far_count (hp : 43≤p) {K : ℕ} (hK : 0<K) :
    (farRows p K).card ≤ 5*p*(p/K+1) := by
  let f := fun r : ℕ => (((Nat.centralBinom (r%p):ZMod p),(↑(r/p:ℕ):ZMod p)),r%p/K)
  have pos : 0<p := by omega
  have hf : Set.MapsTo f ↑(farRows p K) ↑(uncovered p ×ˢ range (p/K+1)) := by
    intro r hr
    obtain ⟨small,mis,_⟩ := absent_digits (mem_filter.mp hr).1
    exact mem_product.mpr ⟨missing_uncovered small mis,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt r pos).le))⟩
  have hinj : Set.InjOn f ↑(farRows p K) := by
    intro r hr t ht eq
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    obtain ⟨h3,h4⟩ := mem_filter.mp ht
    obtain ⟨ra,_,re⟩ := absent_digits h1
    obtain ⟨ta,_,te⟩ := absent_digits h3
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
    obtain ⟨eqc,eqy⟩ := Prod.mk.inj eq1
    have low : r%p=t%p := by
      rcases lt_trichotomy (r%p) (t%p) with h|h|h
      · exact False.elim (forbid_repeat hK ta h2 h eq2 eqc)
      · exact h
      · exact False.elim (forbid_repeat hK ra h4 h eq2.symm eqc.symm)
    have high := congrArg ZMod.val eqy
    rw [re,te] at high
    have d1 := Nat.mod_add_div r p
    rw [low,high,Nat.mod_add_div] at d1
    exact d1.symm
  apply (card_le_card_of_injOn f hf hinj).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (uncovered_bound hp)

theorem total_parametric (hp : 43≤p) {K : ℕ} (hK : 0<K)
    {R : ℝ} (hr : 0≤R) (hpow : 5*(p:ℝ)^3 ≤ R^4) :
    ((omitted (p^2)).card:ℝ) ≤
      (K:ℝ)^2 * (16*(R+6)) + 5*(p:ℝ)*(((p/K:ℕ):ℝ)+1) := by
  have b : ((omitted (p^2)).card:ℝ) ≤ (nearRows p K).card + ((farRows p K).card:ℝ) := by
    exact_mod_cast row_split K
  exact b.trans (add_le_add (short_count hp K hr hpow) (by exact_mod_cast far_count hp hK))

end SquarePlane

end

open SquareResidues
namespace SquarePlane

/-- A joint estimate improving the bound obtained by summing all rows. -/
theorem prime_square_improved {p : ℕ} (hp : p.Prime) :
    (omitted (p^2)).card^12 ≤ 19^12*p^19 := by
  have inst : Fact p.Prime := ⟨hp⟩
  let u := (p:ℝ)^((↑(12:ℕ):ℝ)⁻¹)
  have pos := hp.pos
  have up : 0<u := by dsimp [u];positivity
  have u12 : u^12=(p:ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  suffices ((omitted (p^2)).card:ℝ) ≤ 19*u^19 by
    have final : ((omitted (p^2)).card:ℝ)^12 ≤ (19:ℝ)^12*p^19 := by
      refine (pow_le_pow_left₀ (by positivity) this 12).trans_eq ?_
      rw [mul_pow,← pow_mul u, mul_comm 19 12, pow_mul, u12]
    exact_mod_cast final
  by_cases sm : u ≤ 9/5
  · have s : u^5 ≤ 19 := (pow_le_pow_left₀ up.le sm 5).trans (by norm_num)
    calc
      _ ≤ (p:ℝ)^2 := by exact_mod_cast omitted_le (p^2)
      _ = u^5*u^19 := by rw [←u12];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s (by positivity)
  have ge : 9/5 ≤ u := le_of_not_ge sm
  have pl : 43 ≤ (p:ℝ) := by
    rw [←u12]
    exact (by norm_num : (43:ℝ)≤(9/5:ℝ)^12).trans (pow_le_pow_left₀ (by norm_num) ge 12)
  have large : 43≤p := by exact_mod_cast pl
  let R := (3/2:ℝ)*u^9
  have rpos : 0≤R := by unfold R; positivity
  have rpow : 5*(p:ℝ)^3 ≤ R^4 := by
    rw [←u12]
    unfold R
    calc
      _ ≤ (3/2:ℝ)^4*(u^12)^3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  let K := ⌈u^5/2⌉₊
  have kl : u^5/2 ≤ (K:ℝ) := Nat.le_ceil _
  have kp : 0 < (K:ℝ) := (show (0:ℝ)<u^5/2 by positivity).trans_le kl
  have kpos : 0 < K := by exact_mod_cast kp
  have ku : (K:ℝ) ≤ (5/9:ℝ)*u^5 := by
    have h1 : 18 ≤ u^5 := (by norm_num : (18:ℝ)≤(9/5:ℝ)^5).trans
      (pow_le_pow_left₀ (by norm_num) ge 5)
    have h2 : (K:ℝ) < u^5/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have kb : ((p/K:ℕ):ℝ)+1 ≤ (21/10:ℝ)*u^7 := by
    have h1 : 10 ≤ u^7 := (by norm_num : (10:ℝ)≤(9/5:ℝ)^7).trans
      (pow_le_pow_left₀ (by norm_num) ge 7)
    have h2 : ((p/K:ℕ):ℝ) ≤ 2*u^7 := by
      apply le_of_mul_le_mul_right _ kp
      calc
        _ ≤ (p:ℝ) := by exact_mod_cast Nat.div_mul_le_self p K
        _ = 2*u^7*(u^5/2) := by rw [←u12];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left kl (by positivity)
    linarith
  have rb : 16*(R+6) ≤ 25*u^9 := by
    have h1 : 96 ≤ u^9 := (by norm_num : (96:ℝ)≤(9/5:ℝ)^9).trans
      (pow_le_pow_left₀ (by norm_num) ge 9)
    unfold R
    linarith
  calc
    _ ≤ _ := total_parametric large kpos rpos rpow
    _ ≤ ((5/9:ℝ)*u^5)^2 * (25*u^9) + 5*p*((21/10:ℝ)*u^7) :=
      add_le_add (mul_le_mul (pow_le_pow_left₀ kp.le ku 2) rb (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left kb (by positivity))
    _ = (25*(5/9:ℝ)^2+5*(21/10:ℝ))*u^19 := by rw [←u12];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SquarePlane
