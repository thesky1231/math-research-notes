import WeilBridge

/-!
# Explicit large-prime thresholds for the reflected subgroup
The remaining hypothesis is the pairwise Weil estimate identified in
the mathematical note. The proof below checks the constants and cutoffs.
-/
noncomputable section
open Real ZMod
namespace OrderBridge

lemma real_average {p K : ℕ} {u : ℝ} (hu : 31≤u) (pe : (p:ℝ)=u^4)
    (kl : 6*u/5≤K) (ku : (K:ℝ)≤6*u/5+1) :
    averageError p K ≤ (169/100:ℝ)*u^3 := by
  have up : 0≤u := by linarith
  have kp : 0<(K:ℝ) := by linarith
  have root : √(p:ℝ)=u^2 := by
    rw [pe,show u^4=(u^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have first : (p:ℝ)/K ≤ (5/6:ℝ)*u^3 := by
    rw [div_le_iff₀ kp,pe]
    nlinarith [mul_le_mul_of_nonneg_right kl (show 0≤u^3 by positivity)]
  have second : (((K:ℝ)-1)*(2*K+5))/(3*K) ≤ (4/5:ℝ)*u+5/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ku kp.le]
  have third : 2*((K:ℝ)-1)*(K-2)/(3*K) ≤ (4/5:ℝ)*u+2/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ku kp.le]
  unfold averageError
  rw [root]
  have sb := mul_le_mul_of_nonneg_right second (sq_nonneg u)
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u),mul_le_mul_of_nonneg_right hu up]

lemma real_packet {p K : ℕ} {v : ℝ} (vp : 0≤v) (vl : 31≤v^2) (pe : (p:ℝ)=v^8)
    (kl : 6*v^2/5≤K) (ku : (K:ℝ)≤6*v^2/5+1) :
    packet p K ≤ (23/25:ℝ)*v^7 := by
  have vv : 111/20 ≤ v := by nlinarith
  have k2 : 2 ≤ K := by
    have : (2:ℝ)≤K := by linarith
    exact_mod_cast this
  have low : (↑(p/2+2-K:ℕ):ℝ) ≤ (p:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (by omega : (p/2+2-K)*2≤p)
  have first := real_average vl (show (p:ℝ)=(v^2)^4 by rw [pe];ring) kl ku
  have er : (↑(p/2+2-K:ℕ):ℝ)*averageError p K ≤ (1839/2000*v^7)^2 := by
    calc
      _ ≤ ((p:ℝ)/2)*((169/100:ℝ)*(v^2)^3) :=
        mul_le_mul low first (average_nonneg p k2) (by positivity)
      _ = (169/200:ℝ) * (v^7)^2 := by rw [pe];ring
      _ ≤ _ := by
        rw [mul_pow (1839/2000:ℝ)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have top := Real.sqrt_le_iff.mpr ⟨show 0 ≤ 1839/2000*v^7 by positivity,er⟩
  have big : 2400≤v^5 := (by norm_num : (2400:ℝ)≤(111/20:ℝ)^5).trans
    (pow_le_pow_left₀ (by norm_num) vv 5)
  unfold packet
  linarith [mul_le_mul_of_nonneg_right big (sq_nonneg v)]

def window (p : ℕ) : ℕ := ⌈6*((p:ℝ)^((↑(8:ℕ):ℝ)⁻¹))^2/5⌉₊

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma threshold_data (hp : 31^4≤p) :
    let v := (p:ℝ)^((↑(8:ℕ):ℝ)⁻¹)
    2≤window p ∧ window p ≤ p/2 ∧
    packet p (window p) ≤ (23/25:ℝ)*v^7 ∧ 3*packet p (window p) < (↑(p/2:ℕ):ℝ) := by
  intro v
  have vp : 0≤v := by unfold v;positivity
  have pe : (p:ℝ)=v^8 := (Real.rpow_inv_natCast_pow (by positivity) (by decide : (8:ℕ)≠0)).symm
  have h1 : (31:ℝ)^4 ≤ (p:ℝ) := by exact_mod_cast hp
  have vl : 31 ≤ v^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (sq_nonneg v)
    rw [←pow_mul,show 2*4=8 by decide,←pe]
    exact h1
  have kl : 6*v^2/5≤(window p:ℝ) := Nat.le_ceil _
  have ku : (window p:ℝ)≤6*v^2/5+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤6*v^2/5)).le
  have twice : 2≤window p := by
    have : (2:ℝ)≤window p := by linarith
    exact_mod_cast this
  have short : window p ≤ p/2 := by
    have large : 10≤v^6 := by
      have := pow_le_pow_left₀ (by norm_num) vl 3
      rw [←pow_mul,show 2*3=6 by decide] at this
      linarith
    have : 2*(window p:ℝ)≤(p:ℝ) := by
      rw [pe]
      linarith [mul_le_mul_of_nonneg_right large (sq_nonneg v)]
    have nat : 2*window p≤p := by exact_mod_cast this
    omega
  have pack := real_packet vp vl pe kl ku
  refine ⟨twice,short,pack,?_⟩
  have vv : 111/20 ≤ v := by nlinarith
  have extra : 34≤v^7 :=
    (by norm_num : (34:ℝ)≤(111/20:ℝ)^7).trans (pow_le_pow_left₀ (by norm_num) vv 7)
  have hl : (p:ℝ) ≤ 2*(↑(p/2:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : p≤2*(p/2)+1)
  linarith [mul_le_mul_of_nonneg_right vv (by positivity : 0≤v^7)]

theorem large_order (hp : 31^4≤p) (weil : WeilPairs p (window p))
    (ord : 2*((p:ℝ)^((↑(8:ℕ):ℝ)⁻¹))^7 ≤ (orderOf (16:ZMod p):ℝ) ∨
        p-1≤4*orderOf (16:ZMod p)) : Full p := by
  obtain ⟨two,small,pack,less⟩ := threshold_data hp
  let q := orderOf (16:ZMod p)
  let v := (p:ℝ)^((↑(8:ℕ):ℝ)⁻¹)
  change 2*v^7 ≤ (q:ℝ) ∨ p-1 ≤ 4*q at ord
  have p43 : 43≤p := by omega
  have qp : 0<q := order_positive p43
  have qpr : 0<(q:ℝ) := by exact_mod_cast qp
  have hh : (↑(p-1-q:ℕ):ℝ) ≤ 2*(↑(p/2:ℕ):ℝ) := by
    exact_mod_cast (by omega : p-1-q≤2*(p/2))
  have vp : 0<v := by
    have : 0<p := by omega
    unfold v; positivity
  have hpos : 0<(↑(p/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0<p/2)
  have nonneg : 0≤packet p (window p) := by
    have kt : (2:ℝ)≤window p := by exact_mod_cast two
    unfold packet
    linarith [Real.sqrt_nonneg ((↑(p/2+2-window p:ℕ):ℝ)*averageError p (window p))]
  apply cover_from_weil p43 two small weil
  change (↑(p-1-q:ℕ):ℝ)*packet p (window p) < (q:ℝ)*(↑(p/2:ℕ):ℝ)
  rcases ord with big|index
  · have pq : 2*packet p (window p)<(q:ℝ) := by
      change packet p (window p) ≤ (23/25:ℝ)*v^7 at pack
      linarith [pow_pos vp 7]
    exact (mul_le_mul_of_nonneg_right hh nonneg).trans_lt
      (by linarith [mul_lt_mul_of_pos_right pq hpos])
  · have sm : (↑(p-1-q:ℕ):ℝ)≤3*(q:ℝ) := by exact_mod_cast (by omega : p-1-q≤3*q)
    exact (mul_le_mul_of_nonneg_right sm nonneg).trans_lt
      (by linarith [mul_lt_mul_of_pos_left less qpr])

end OrderBridge
