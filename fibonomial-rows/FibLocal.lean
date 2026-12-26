import FibModFour

/-!
# Elementary facts on scaled factors of integer polynomials
-/

namespace FibRoot.Triples.Gap

open Polynomial Finset

variable {F G H A B : ℤ[X]} {a : ℤ} {d j k : ℕ}

/-- Cancel powers of two from a product in Z[X] without localization. -/
lemma split_scaling (h : F * G = C ((2 : ℤ)^k) * H) :
    ∃ (b c : ℕ) (U V : ℤ[X]), b + c = k ∧ F = C ((2 : ℤ)^b) * U ∧
      G = C ((2 : ℤ)^c) * V ∧ U * V = H := by
  induction k generalizing F G with
  | zero => exact ⟨0,0,F,G,rfl,by simp,by simp,by simpa using h⟩
  | succ k ih =>
    have hz : red F * red G = 0 := by
      rw [← map_mul,h,pow_succ',map_mul C,map_ofNat,map_mul,map_mul,red_two,zero_mul,zero_mul]
    rcases mul_eq_zero.mp hz with hf | hg
    · obtain ⟨u,hu⟩ := red_zero_dvd hf
      have he : u * G = C ((2 : ℤ)^k) * H := by
        apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
        rw [hu,pow_succ',map_mul,map_ofNat,mul_assoc,mul_assoc] at h
        exact h
      obtain ⟨b,c,U,V,hk,hU,hV,hUV⟩ := ih he
      exact ⟨b+1,c,U,V,by omega,by rw [hu,hU,pow_succ',map_mul,mul_assoc],hV,hUV⟩
    obtain ⟨v,hv⟩ := red_zero_dvd hg
    have he : F * v = C ((2 : ℤ)^k) * H := by
      apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
      rw [hv,pow_succ',map_mul,map_ofNat,mul_left_comm F,mul_assoc] at h
      exact h
    obtain ⟨b,c,U,V,hk,hU,hV,hUV⟩ := ih he
    exact ⟨b,c+1,U,V,by omega,hU,by rw [hv,hV,pow_succ',map_mul,mul_assoc],hUV⟩

lemma pullback_scaling (hb : (red B).natDegree ≠ 0)
    (h : F.comp B = C ((2 : ℤ)^k) * H) :
    ∃ U : ℤ[X], F = C ((2 : ℤ)^k) * U ∧ U.comp B = H := by
  induction k generalizing F with
  | zero => exact ⟨F,by simp,by simpa using h⟩
  | succ k ih =>
    have hz : red F = 0 := by
      apply comp_injective hb
      rw [← red_comp,h,pow_succ',map_mul C,map_ofNat,map_mul,map_mul,red_two,zero_mul,zero_mul,
        zero_comp]
    obtain ⟨u,hu⟩ := red_zero_dvd hz
    rw [hu,mul_comp,C_comp,pow_succ',map_mul,map_ofNat,mul_assoc] at h
    obtain ⟨v,hv,hv'⟩ := ih (mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) h)
    exact ⟨v,by rw [hu,hv,pow_succ',map_mul,mul_assoc],hv'⟩

private lemma exp_le {x y : ℤ} {r s : ℕ} (hx : (x : ZMod 2) ≠ 0)
    (he : x * 2^r = y * 2^s) : s ≤ r := by
  by_contra! h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  have hz : x = y * 2^m * 2 := by
    apply mul_right_cancel₀ (pow_ne_zero r (by decide : (2 : ℤ) ≠ 0))
    rw [he,hm,pow_add,pow_succ]
    ring
  apply hx
  rw [hz, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide,mul_zero]

lemma scaled_degree (hf : F.comp (lin a (2^d)) = C ((2 : ℤ)^k) * A)
    (hn : red A ≠ 0) (hc : (red (F.comp (C a + X))).coeff j ≠ 0) :
    k ≤ d * j ∧ d * (red A).natDegree ≤ k ∧
      (k = d * j → j ≤ (red A).natDegree) := by
  let T := F.comp (C a + X)
  have he (i : ℕ) : T.coeff i * 2^(d*i) = A.coeff i * 2^k := by
    rw [show lin a (2^d) = (C a + X).comp (C (2^d) * X) by simp [lin],
      ← comp_assoc] at hf
    have h := congrArg (fun q : ℤ[X] => q.coeff i) hf
    rw [comp_C_mul_X_coeff, ← pow_mul, coeff_C_mul, mul_comm ((2 : ℤ)^k)] at h
    exact h
  have hn' : ((A.coeff (red A).natDegree : ℤ) : ZMod 2) ≠ 0 := by
    rw [← red_coeff]
    exact leadingCoeff_ne_zero.mpr hn
  rw [red_coeff] at hc
  refine ⟨exp_le hc (he j), exp_le hn' (he _).symm, ?_⟩
  intro hk
  have eq : T.coeff j = A.coeff j := by
    apply mul_right_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))
    simpa only [hk] using he j
  apply le_natDegree_of_ne_zero
  rw [red_coeff, ← eq]
  exact hc

lemma divide_prime_power {P U V W : (ZMod 2)[X]} (hp : Prime P)
    (h : U*V = P^k * W) :
    ∃ (i j : ℕ) (A B : (ZMod 2)[X]), i+j=k ∧ U=P^i*A ∧ V=P^j*B ∧ A*B=W := by
  induction k generalizing U V with
  | zero => exact ⟨0,0,U,V,rfl,by simp,by simp,by simpa using h⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    have hd : P ∣ U*V := ⟨_,h⟩
    rcases hp.dvd_or_dvd hd with ⟨u,hu⟩ | ⟨v,hv⟩
    · rw [hu, mul_assoc] at h
      obtain ⟨i,j,A,B,hij,hA,hB,hAB⟩ := ih (mul_left_cancel₀ hp.ne_zero h)
      exact ⟨i+1,j,A,B,by omega,by rw [hu,hA,pow_succ',mul_assoc],hB,hAB⟩
    rw [hv,mul_left_comm U] at h
    obtain ⟨i,j,A,B,hij,hA,hB,hAB⟩ := ih (mul_left_cancel₀ hp.ne_zero h)
    exact ⟨i,j+1,A,B,by omega,hA,by rw [hv,hB,pow_succ',mul_assoc],hAB⟩

private lemma unital {P Q : (ZMod 2)[X]} (h : P*Q=1) : P=1 ∧ Q=1 := by
  have hd := natDegree_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
  rw [h,natDegree_one] at hd
  have ha := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
  have h₀ : P.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,C_0] at ha
    exact left_ne_zero_of_mul_eq_one h ha
  have h₁ := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h₀
  rw [h₁, C_1] at ha
  rw [ha, one_mul] at h
  exact ⟨ha,h⟩

lemma split_mod_two {m : ℕ} (hfg : Phi (Q m) = F*G) :
    ∃ u v u' v' : ℕ, u+u'=evenCount m ∧ v+v'=oddCount m ∧
      red F = X^u * (X+1)^v ∧ red G = X^u' * (X+1)^v' := by
  have h := mod_two_all m
  rw [hfg,map_mul] at h
  obtain ⟨u,u',U,U',hu,hU,hU',hp⟩ := divide_prime_power prime_X h
  have prime : Prime (X+1 : (ZMod 2)[X]) := by
    simpa [CharTwo.sub_eq_add] using (prime_X_sub_C (1 : ZMod 2))
  have hh : U*U'=(X+1)^(oddCount m)*1 := by rw [hp,mul_one]
  obtain ⟨v,v',V,V',hv,hV,hV',hp'⟩ := divide_prime_power prime hh
  obtain ⟨h₁,h₂⟩ := unital hp'
  exact ⟨u,v,u',v',hu,hv,by rw [hU,hV,h₁,mul_one],by rw [hU',hV',h₂,mul_one]⟩

lemma red_degree_pair {m : ℕ} {f g : ℤ[X]} (h : Q m = f * g) :
    (red (Phi f)).natDegree = f.natDegree ∧
    (red (Phi g)).natDegree = g.natDegree := by
  rw [red_phi, red_phi]
  have hm := (Q_monic m).1
  have hn : f * g ≠ 0 := h ▸ hm.ne_zero
  have hn' : red f * red g ≠ 0 := by
    rw [← map_mul, ← h]
    exact (hm.map (Int.castRingHom (ZMod 2))).ne_zero
  have he : (red (Q m)).natDegree = (Q m).natDegree :=
    hm.natDegree_map (Int.castRingHom (ZMod 2))
  rw [h,map_mul,natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have hf : (red f).natDegree ≤ f.natDegree := natDegree_map_le
  have hg : (red g).natDegree ≤ g.natDegree := natDegree_map_le
  omega

lemma root_degree {u v : ℕ} (h : red F = X^u*(X+1)^v) :
    (red F).natDegree = u+v := by
  rw [h]
  have hm := monic_X_add_C (1 : ZMod 2)
  rw [C_1] at hm
  rw [(monic_X.pow _).natDegree_mul (hm.pow _), natDegree_X_pow]
  have hh := natDegree_X_add_C (1 : ZMod 2)
  rw [C_1] at hh
  rw [natDegree_pow, hh, Nat.mul_one]

lemma even_coeff {u v : ℕ} (h : red F = X^u*(X+1)^v) :
    (red (F.comp (C 16 + X))).coeff u ≠ 0 := by
  rw [red_comp,h,map_add,red_C,red_X,show ((16 : ℤ) : ZMod 2) = 0 by decide,C_0,zero_add,comp_X]
  have h₁ := coeff_X_pow_mul (((X : (ZMod 2)[X])+1)^v) u 0
  rw [zero_add, coeff_zero_eq_eval_zero ((X+1)^v)] at h₁
  rw [h₁]
  simp

lemma odd_coeff {u v : ℕ} (h : red F = X^u*(X+1)^v) (ha : (a : ZMod 2) = 1) :
    (red (F.comp (C a + X))).coeff v ≠ 0 := by
  rw [red_comp,h,map_add,red_C,red_X,ha,C_1,mul_comp,pow_comp,X_comp,
    pow_comp,add_comp,X_comp,one_comp,
    show (1 : (ZMod 2)[X])+X+1=X by rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  have h₁ := coeff_mul_X_pow (((1 : (ZMod 2)[X])+X)^u) v 0
  rw [zero_add, coeff_zero_eq_eval_zero ((1+X)^u)] at h₁
  rw [h₁]
  simp

end FibRoot.Triples.Gap
