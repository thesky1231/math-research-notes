import Mathlib

/-! Exact polynomial extraction used in the NP-hardness reduction for
the full ripping polynomial. Each known weight has larger degree than the
entire later contribution and the unknown low-degree remainder. -/

namespace TreeRipping
open Polynomial

private theorem quotient_unique {w a b e f : ℚ[X]}
    (he : e.degree<w.degree) (hf : f.degree<w.degree)
    (h : w*a+e=w*b+f) : a=b := by
  by_contra hn
  have hw : w≠0 := by rintro rfl; simp at he
  have eq : w*(a-b) = f-e := by linear_combination h
  have bound := (degree_sub_le f e).trans_lt (max_lt hf he)
  rw [←eq,degree_mul,degree_eq_natDegree hw,degree_eq_natDegree (sub_ne_zero.mpr hn)] at bound
  exact (not_lt_of_ge (by exact_mod_cast (Nat.le_add_right w.natDegree (a-b).natDegree))) bound

theorem extract_quotient {w a e : ℚ[X]} (he : e.degree<w.degree) :
    (w*a+e)/w=a := by
  have hw : w≠0 := by rintro rfl; simp at he
  exact quotient_unique (Polynomial.degree_mod_lt _ hw) he (EuclideanDomain.div_add_mod _ _)

noncomputable def decode : List ℚ[X] → ℚ[X] → List ℚ[X]
  | [], _ => []
  | w::ws, p => let a := p/w; a :: decode ws (p-w*a)

private theorem degree_tail_lt (ws : List ℚ[X]) (e : ℚ[X]) (d : WithBot ℕ)
    (he : e.degree<d) (hs : ∀ p∈ws, p.degree<d) :
    (e+ws.sum).degree<d := by
  induction ws with
  | nil => simpa
  | cons p ps ih =>
    rw [List.sum_cons,show e+(p+ps.sum)=p+(e+ps.sum) by ring]
    exact (degree_add_le _ _).trans_lt (max_lt (hs p (by simp))
      (ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))))

/-- Recovery of all unknown coefficient polynomials from their weighted sum,
including an arbitrary unobserved lower-degree noise polynomial. -/
theorem decode_separated (layers : List (ℚ[X] × ℚ[X])) (noise : ℚ[X])
    (low : ∀ x∈layers, noise.degree<x.1.degree)
    (separated : layers.Pairwise (fun x y => (y.1*y.2).degree<x.1.degree)) :
    decode (layers.map Prod.fst) (noise+(layers.map (fun x => x.1*x.2)).sum) =
      layers.map Prod.snd := by
  induction layers with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,a⟩ := x
    obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp separated
    let tail := noise+(xs.map (fun x => x.1*x.2)).sum
    have lt : tail.degree<w.degree := by
      apply degree_tail_lt _ _ _ (low (w,a) (by simp))
      intro p hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact hfirst y hy
    simp only [List.map_cons,List.sum_cons,decode]
    change let p := noise+(w*a+(xs.map (fun x => x.1*x.2)).sum);
      p/w :: decode (xs.map Prod.fst) (p-w*(p/w)) = a :: xs.map Prod.snd
    have rep : noise+(w*a+(xs.map (fun x => x.1*x.2)).sum)=w*a+tail := by dsimp [tail]; ring
    dsimp only
    rw [rep,extract_quotient lt,add_sub_cancel_left]
    exact congrArg (List.cons a) (ih (fun y hy => low y (List.mem_cons_of_mem _ hy)) hrest)

end TreeRipping

#print axioms TreeRipping.decode_separated
