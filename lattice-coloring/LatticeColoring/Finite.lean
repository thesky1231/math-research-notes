import LatticeColoring.Definitions

open OMA.S_oeis_a382518

namespace LatticeBins

private def latticeTest (n : ℕ) : Bool :=
  (List.range (n.sqrt + 1)).any fun x => decide (x^2 + (n-x^2).sqrt^2 = n)

private theorem latticeTest_correct (n : ℕ) : latticeTest n = true ↔ latticeLength n := by
  unfold latticeTest latticeLength
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, _, of_decide_eq_true hx⟩
  · rintro ⟨x, y, h⟩
    have hx : x ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    have he : n-x^2 = y*y := by nlinarith [Nat.sub_add_cancel (show x^2 ≤ n by omega)]
    exact ⟨x, List.mem_range.mpr (by omega), by simp [he, Nat.sqrt_eq, h]⟩

/-- Four times the squared determinant of the two displacement vectors. -/
private def heron (a b c : ℕ) : ℤ := 4*(a:ℤ)*b - ((a:ℤ)+b-c)^2

private def possible (a b c : ℕ) : Bool :=
  let e := heron a b c
  decide (0 < e ∧ ((e.toNat.sqrt : ℕ) : ℤ)^2 = e)

private theorem possible_of_triangle {a b c : ℕ} (h : triangle a b c) : possible a b c = true := by
  obtain ⟨x,y,u,v,hn,ha,hb,hc⟩ := h
  let t : ℤ := 2*(x*v-y*u)
  have ht : t ≠ 0 := by dsimp [t]; omega
  have he : heron a b c = t^2 := by
    unfold heron t
    rw [← ha, ← hb, ← hc]
    ring
  have he' : heron a b c = ((t.natAbs : ℕ) : ℤ)^2 := by rw [Int.natAbs_sq]; exact he
  have hs : (heron a b c).toNat = t.natAbs*t.natAbs := by
    rw [he', pow_two, ← Nat.cast_mul, Int.toNat_natCast]
  unfold possible
  apply decide_eq_true
  exact ⟨by rw [he]; exact sq_pos_of_ne_zero ht, by rw [hs, Nat.sqrt_eq, ← he']⟩

private def lengthSq (x y : ℤ) : ℕ := x.natAbs^2+y.natAbs^2

private theorem lengthSq_cast (x y : ℤ) : (lengthSq x y : ℤ) = x^2+y^2 := by
  simp only [lengthSq, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]

structure BlockWitness where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ

private def blocks (T : ℕ → ℕ) (n k : ℕ) (w : BlockWitness) : Bool :=
  let a := lengthSq w.x w.y
  let b := lengthSq w.u w.v
  decide (0<a ∧ a<b ∧ b<n ∧ T a=k ∧ T b=k ∧ w.x*w.v ≠ w.y*w.u ∧
    lengthSq (w.x-w.u) (w.y-w.v) = n)

private theorem blocks_sound {T : ℕ → ℕ} {n k : ℕ} {w : BlockWitness}
    (ok : blocks T n k w = true) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ b<n ∧ T a=k ∧ T b=k ∧ triangle a b n := by
  let a := lengthSq w.x w.y
  let b := lengthSq w.u w.v
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := of_decide_eq_true ok
  refine ⟨a,b,h1,h2,h3,h4,h5,w.x,w.y,w.u,w.v,h6, (lengthSq_cast _ _).symm,
    (lengthSq_cast _ _).symm, ?_⟩
  rw [←lengthSq_cast, h7]

private def clear (T : ℕ → ℕ) (n k : ℕ) : Bool :=
  let same := (List.range n).filter fun a => decide (0<a ∧ T a=k)
  same.all fun a => same.all fun b => decide (b ≤ a) || !(possible a b n)

private theorem clear_sound {T : ℕ → ℕ} {n k : ℕ} (ok : clear T n k = true)
    {a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b<n) (hta : T a=k) (htb : T b=k)
    (tri : triangle a b n) : False := by
  let s := (List.range n).filter fun a => decide (0<a ∧ T a=k)
  have ma : a∈s := by simp [s, ha, hta]; omega
  have mb : b∈s := by
    have hb0 : 0<b := by omega
    simp [s, hb, hb0, htb]
  have flag := List.all_eq_true.mp (List.all_eq_true.mp ok a ma) b mb
  simp [Nat.not_le_of_lt hab, possible_of_triangle tri] at flag

private def validRow (T : ℕ → ℕ) (W : ℕ → ℕ → BlockWitness) (n : ℕ) : Bool :=
  if T n=0 then !(latticeTest n)
  else latticeTest n && decide (T n ≤ 4) &&
    ((List.range (T n)).all fun k => decide (k=0) || blocks T n k (W n k)) &&
    (decide (T n=4) || clear T n (T n))

/-- The value 4 represents every greedy bin numbered 4 or higher. -/
private theorem reflect {B : ℕ} {T : ℕ → ℕ} {W : ℕ → ℕ → BlockWitness}
    (rows : ∀ n, 0<n → n≤B → validRow T W n=true) {bin : ℕ → ℕ}
    (greed : greedy bin) : ∀ n, 0<n → n≤B → min 4 (bin n)=T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hB
    have vr := rows n hn hB
    rcases greed n hn with ⟨gl, gz⟩
    by_cases zero : T n=0
    · have flag : latticeTest n=false := by simpa [validRow,zero] using vr
      have emp : ¬ latticeLength n := by
        intro lat
        have := (latticeTest_correct n).mpr lat
        simp_all
      rw [gz emp,zero]; decide
    · simp only [validRow, if_neg zero, Bool.and_eq_true, decide_eq_true_eq] at vr
      obtain ⟨⟨⟨lat,cap⟩,bs⟩,cs⟩ := vr
      obtain ⟨adm,least⟩ := gl ((latticeTest_correct n).mp lat)
      change admissible bin n (bin n) at adm
      have lb : T n ≤ bin n := by
        by_contra! less
        have flag := List.all_eq_true.mp bs (bin n) (List.mem_range.mpr less)
        have pos := adm.1
        have nz : bin n ≠ 0 := by omega
        have bk : blocks T n (bin n) (W n (bin n))=true := by simpa [nz] using flag
        obtain ⟨a,b,ha,hab,hb,ta,tb,tri⟩ := blocks_sound bk
        have ai := ih a (by omega) ha (by omega)
        have bi := ih b hb (by omega) (by omega)
        exact adm.2 ⟨a,b,ha,hab,hb, by omega, by omega,tri⟩
      by_cases full : T n=4
      · omega
      · have clean : clear T n (T n)=true := by simpa [full] using cs
        have ok : admissible bin n (T n) := by
          refine ⟨by omega, ?_⟩
          rintro ⟨a,b,ha,hab,hb,ac,bc,tri⟩
          have ai := ih a (by omega) ha (by omega)
          have bi := ih b hb (by omega) (by omega)
          exact clear_sound clean ha hab hb (by omega) (by omega) tri
        have ub := least ok
        omega


/- Rows are indexed by squared edge length. A zero denotes a non-lattice length, and 4 represents every bin numbered 4 or higher. -/
private def classData : Array ℕ := #[
  0, 1, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 3, 0, 0,
  1, 3, 1, 0, 2, 0, 0, 0, 0, 3, 4, 0, 0, 3, 0, 0,
  1, 0, 4, 0, 1, 3, 0, 0, 2, 3, 0, 0, 0, 2, 0, 0,
  0, 1, 4, 0, 4, 2, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0,
  1, 3, 0, 0, 4, 0, 0, 0, 2, 3, 4, 0, 0, 0, 0, 0,
  4, 1, 4, 0, 0, 3, 0, 0, 0, 3, 4, 0, 0, 0, 0, 0,
  0, 3, 1, 0, 4, 3, 0, 0, 2, 0, 4, 0, 0, 3, 0, 0,
  0, 3, 0, 0, 4, 3, 0, 0, 0, 1, 4, 0, 0, 2, 0, 0,
  1, 0, 4, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0,
  1, 3, 4, 0, 4, 2, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0,
  4, 0, 1, 0, 4, 0, 0, 0, 0, 3, 4, 0, 0, 3, 0, 0,
  0, 0, 1, 0, 4, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0,
  0, 3, 4, 0, 1, 3, 0, 0, 2
]

/- Each of the three witness slots per row encodes four signed coordinates in base 64, biased by 32. Only slots for bins that must be blocked are read. -/
private def witnessData : Array ℕ := #[
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8513632,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8509536, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8509600, 7731170, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8505440, 8771745, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8505504, 8521760, 7468963, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8505568, 8247457, 8521760, 8505441, 9029857,
  9292065, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8509602, 8247394, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8501535, 8521760, 8521760, 8521760, 7456737, 7464931, 9025888, 8521760, 8521760, 8521760, 8521760, 8521760, 7718754, 8497248,
  7981026, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8497312, 8521760, 9025825, 7456801, 7973023, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8497376, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 7710561, 8521760, 8493152, 7710879, 8235295, 8521760, 8521760, 8521760, 8497440, 6940580, 8759648, 8493216,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8493280, 7981155,
  8759585, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7968991, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 7968673, 7452451, 8493344, 7973025, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8489120, 7710690, 9542049, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7186528, 8521760, 8227166, 8489184, 7972962, 8521760, 7186465, 7710881,
  8227103, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8489248, 7968929, 8751456, 8521760, 6923939, 8521760, 8484960, 7968738, 9275681, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8493472,
  7710945, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7186466, 7968993, 8521760, 8485088, 7968866,
  9009504, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8485152, 9017762, 8521760, 8521760, 8521760, 7436510, 8521760, 8521760, 8521760, 8489376, 7973154, 7960863, 8484961,
  7968739, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8489122, 8521760, 9009441, 8521760, 8521760, 8521760, 6657954, 7956703,
  8218911, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8493283, 7968867, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8489440, 6924386, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 6657891, 9017763, 8743264, 8485280,
  7969058, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7956385, 8521760, 8476768, 9005281,
  9267489, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7186468, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 7952797, 7694686, 8521760, 8521760, 8521760, 8485344, 7170207, 7694623, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 6391714, 8521760, 8218976, 8476960, 6907809, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 7952289, 7427873, 8485408, 7952798, 8521760, 6391651, 7956705, 8210719, 8521760, 8521760, 8521760, 8472736, 6907682, 9525665, 6658083,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8472800, 6645538, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8477088, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8472864, 6903713, 8735072, 8521760, 8521760, 8521760, 8521760, 7952862, 8210973, 8521760, 8521760, 8521760, 6125537, 6903967, 7686494, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7186470, 7952609, 8521760, 8477152, 7170209,
  7686431, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8476834, 6903586, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 7952482, 8993120, 8521760, 8521760, 8521760, 8472992, 6645730, 7944479, 6125601,
  6904031, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8477216, 6908065, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760,
  8521760, 8521760, 8521760, 8473056, 6908002, 8521760, 7682208, 6903778, 8468832, 8521760, 8521760, 8521760, 8521760, 6903459, 7419681, 8464480,
  7952355, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8521760, 8464544, 8521760, 8202844
]

def lookup (n : ℕ) : ℕ := classData.getD n 0

private def witnessAt (n k : ℕ) : BlockWitness :=
  let z := witnessData.getD (3*n+k-1) 0
  let coord := fun i : ℕ => (((z / 64^i) % 64 : ℕ) : ℤ) - 32
  ⟨coord 0, coord 1, coord 2, coord 3⟩

private theorem certified : ((List.range 201).all fun n =>
    decide (n=0) || validRow lookup witnessAt n) = true := by decide +kernel

theorem greedy_value_of_certificate {bin : ℕ → ℕ} (g : greedy bin) {n : ℕ}
    (hn : 0<n) (bound : n≤200) : min 4 (bin n)=lookup n := by
  apply reflect (B := 200) (W := witnessAt) _ g n hn bound
  intro j hj h200
  have h := List.all_eq_true.mp certified j (List.mem_range.mpr (by omega))
  simpa [show j≠0 by omega] using h

private theorem even_lookup : ((List.range 201).all fun n =>
   decide (n%2 ≠ 0 ∨ lookup n ≠ 3)) = true := by decide +kernel

theorem small_no_even_three {bin : ℕ → ℕ} (g : greedy bin) {n : ℕ}
    (hn : 0<n) (bound : n≤200) (he : Even n) : bin n≠3 := by
  have v := greedy_value_of_certificate g hn bound
  have t := of_decide_eq_true (List.all_eq_true.mp even_lookup n (List.mem_range.mpr (by omega)))
  obtain ⟨k,hk⟩ := he
  omega

theorem bin2 {bin : ℕ → ℕ} (g : greedy bin) : bin 2 = 1 := by
  have v := greedy_value_of_certificate (n := 2) g (by decide) (by decide)
  have t : lookup 2 = 1 := by decide +kernel
  omega

theorem bin4 {bin : ℕ → ℕ} (g : greedy bin) : bin 4 = 1 := by
  have v := greedy_value_of_certificate (n := 4) g (by decide) (by decide)
  have t : lookup 4 = 1 := by decide +kernel
  omega

theorem bin8 {bin : ℕ → ℕ} (g : greedy bin) : bin 8 = 1 := by
  have v := greedy_value_of_certificate (n := 8) g (by decide) (by decide)
  have t : lookup 8 = 1 := by decide +kernel
  omega

theorem bin16 {bin : ℕ → ℕ} (g : greedy bin) : bin 16 = 1 := by
  have v := greedy_value_of_certificate (n := 16) g (by decide) (by decide)
  have t : lookup 16 = 1 := by decide +kernel
  omega

theorem bin18 {bin : ℕ → ℕ} (g : greedy bin) : bin 18 = 1 := by
  have v := greedy_value_of_certificate (n := 18) g (by decide) (by decide)
  have t : lookup 18 = 1 := by decide +kernel
  omega

theorem bin36 {bin : ℕ → ℕ} (g : greedy bin) : bin 36 = 1 := by
  have v := greedy_value_of_certificate (n := 36) g (by decide) (by decide)
  have t : lookup 36 = 1 := by decide +kernel
  omega

theorem bin10 {bin : ℕ → ℕ} (g : greedy bin) : bin 10 = 2 := by
  have v := greedy_value_of_certificate (n := 10) g (by decide) (by decide)
  have t : lookup 10 = 2 := by decide +kernel
  omega

theorem bin20 {bin : ℕ → ℕ} (g : greedy bin) : bin 20 = 2 := by
  have v := greedy_value_of_certificate (n := 20) g (by decide) (by decide)
  have t : lookup 20 = 2 := by decide +kernel
  omega

theorem bin40 {bin : ℕ → ℕ} (g : greedy bin) : bin 40 = 2 := by
  have v := greedy_value_of_certificate (n := 40) g (by decide) (by decide)
  have t : lookup 40 = 2 := by decide +kernel
  omega

theorem bin13 {bin : ℕ → ℕ} (g : greedy bin) : bin 13 = 3 := by
  have v := greedy_value_of_certificate (n := 13) g (by decide) (by decide)
  have t : lookup 13 = 3 := by decide +kernel
  omega

theorem bin17 {bin : ℕ → ℕ} (g : greedy bin) : bin 17 = 3 := by
  have v := greedy_value_of_certificate (n := 17) g (by decide) (by decide)
  have t : lookup 17 = 3 := by decide +kernel
  omega

theorem bin25 {bin : ℕ → ℕ} (g : greedy bin) : bin 25 = 3 := by
  have v := greedy_value_of_certificate (n := 25) g (by decide) (by decide)
  have t : lookup 25 = 3 := by decide +kernel
  omega

theorem bin29 {bin : ℕ → ℕ} (g : greedy bin) : bin 29 = 3 := by
  have v := greedy_value_of_certificate (n := 29) g (by decide) (by decide)
  have t : lookup 29 = 3 := by decide +kernel
  omega

end LatticeBins
