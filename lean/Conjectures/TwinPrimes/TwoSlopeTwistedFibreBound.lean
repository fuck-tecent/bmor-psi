import Mathlib

theorem Conjectures.TwinPrimes.TwoSlopeTwistedFibreBound : (by
  classical
  exact
    ∀ m : ℕ, ∀ hm : 0 < m,
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ∀ (χ : ZMod m → ℂ), (∀ x, ‖χ x‖ = 1) → (∀ x y, χ (x+y) = χ x*χ y) →
    (∀ z : ZMod m, z ≠ 0 → (∑ s : ZMod m, χ (z*s)) = 0) →
    let g := fun a : ZMod m => (((Finset.univ.filter (fun x : ZMod m => a*x=0)).card):ℝ)
    ∀ (A B C E : ZMod m) (F G : Finset (ZMod m)) (b : ZMod m → ℂ) (K : ℝ),
    (∀ z : ZMod m, ‖∑ x : ZMod m, b x*χ (z*x)‖ ≤ K) →
    ‖∑ x : ZMod m, ∑ j : ZMod m,
      if A*x+(A+B)*j ∈ F ∧ C*x+(C+E)*j ∈ G then b x else 0‖^2 ≤
     K^2 * g (A+B) * g (C+E) * F.card * G.card) := by
  classical
  intro m hm
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro χ hn ha ho g A B C E F G b K hb
  have hnz (u : ZMod m) : χ u ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h0 : χ 0 = 1 := by
    apply mul_left_cancel₀ (hnz 0)
    rw [← ha, add_zero, mul_one]
  have orth (z : ZMod m) :
      (∑ s : ZMod m, χ (z*s)) = if z = 0 then (m : ℂ) else 0 := by
    by_cases hz : z = 0
    · subst z
      simp [h0]
    · rw [ite_eq_right hz, ho z hz]
  let T := fun (H : Finset (ZMod m)) (s : ZMod m) => ∑ y ∈ H, χ (-(y*s))
  have invT (H : Finset (ZMod m)) (x : ZMod m) :
      (∑ s, T H s * χ (x*s)) = if x ∈ H then (m : ℂ) else 0 := by
    simp only [T, Finset.sum_mul]
    rw [Finset.sum_comm]
    have he (y s : ZMod m) : χ (-(y*s)) * χ (x*s) = χ ((x-y)*s) := by
      rw [← ha, sub_mul, sub_eq_add_neg, add_comm]
    simp only [he, orth, sub_eq_zero]
    exact Finset.sum_ite_eq H x (fun _ => (m : ℂ))
  have hs (z : ZMod m) : starRingEnd ℂ (χ (-z)) = χ z := by
    apply mul_left_cancel₀ (hnz (-z))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, ← ha, neg_add_cancel, h0]
    simp
  have energy (H : Finset (ZMod m)) :
      (∑ s, ‖T H s‖ ^ 2) = (m : ℝ) * H.card := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    calc
      _ = ∑ s, ∑ y ∈ H, T H s * χ (y*s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Finset.mul_sum]
        have ht : starRingEnd ℂ (T H s) = ∑ y ∈ H, χ (y*s) := by
          simp only [T, map_sum, hs]
        rw [ht]
      _ = _ := by
        rw [Finset.sum_comm]
        calc
          _ = ∑ _y ∈ H, (m : ℂ) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [invT, ite_eq_left hy]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let D := A+B
  let L := C+E
  let U := (Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m))
  let r := fun p : ZMod m × ZMod m => D*p.1 + L*p.2
  let q := fun p : ZMod m × ZMod m => A*p.1 + C*p.2
  let P := U.filter fun p => r p = 0
  let W := fun p : ZMod m × ZMod m => T F p.1 * T G p.2
  let V := fun z : ZMod m => ∑ x, b x * χ (z*x)
  let f := fun x j : ZMod m => if A*x+D*j ∈ F ∧ C*x+L*j ∈ G then b x else 0
  have point (x j : ZMod m) :
      (m : ℂ)^2 * f x j =
        ∑ p ∈ U, W p * (b x * χ (q p*x)) * χ (r p*j) := by
    calc
      _ = b x * (∑ s, T F s * χ ((A*x+D*j)*s)) *
          (∑ t, T G t * χ ((C*x+L*j)*t)) := by
        rw [invT, invT]
        by_cases hF : A*x+D*j ∈ F
        · by_cases hG : C*x+L*j ∈ G
          · simp [f, hF, hG]
            ring
          · simp [f, hG]
        · simp [f, hF]
      _ = _ := by
        unfold U
        rw [Finset.sum_product, Finset.mul_sum _ _ (b x), Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        have hχ : χ ((A*x+D*j)*s) * χ ((C*x+L*j)*t) =
            χ (q (s,t)*x) * χ (r (s,t)*j) := by
          rw [← ha, ← ha]
          congr 1
          dsimp only [q, r]
          ring
        calc
          _ = W (s,t) * b x * (χ ((A*x+D*j)*s) * χ ((C*x+L*j)*t)) := by
            dsimp only [W]
            ring
          _ = _ := by rw [hχ]; ring
  have total : (m : ℂ) * (∑ x, ∑ j, f x j) = ∑ p ∈ P, W p * V (q p) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
    rw [← mul_assoc, ← sq]
    simp only [Finset.mul_sum, point]
    calc
      _ = ∑ x, ∑ p ∈ U, ∑ j, W p * (b x * χ (q p*x)) * χ (r p*j) := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        unfold P
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [← Finset.mul_sum, orth]
        by_cases h : r p = 0
        · rw [ite_eq_left h, ite_eq_left h, ← Finset.sum_mul, ← Finset.mul_sum]
          unfold V
          ring
        · simp [h]
  have fibre (a w : ZMod m) (v : ℝ) :
      (∑ t : ZMod m, if w + a*t = 0 then v^2 else 0) ≤ g a * v^2 := by
    let J := Finset.univ.filter fun t : ZMod m => w + a*t = 0
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change (J.card : ℝ) ≤ _
    unfold g
    apply Nat.cast_le.mpr
    by_cases hj : J.Nonempty
    · obtain ⟨u, hu⟩ := hj
      refine Finset.card_le_card_of_injOn (fun t => t-u) ?_ ?_
      · intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mul_sub, sub_eq_zero]
        exact add_left_cancel ((Finset.mem_filter.mp ht).2.trans
          (Finset.mem_filter.mp hu).2.symm)
      · intro s _ t _ h
        exact sub_left_injective h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hj, Finset.card_empty]
      exact Nat.zero_le _
  have left : (∑ p ∈ P, ‖T F p.1‖^2) ≤ g L * ((m : ℝ) * F.card) := by
    unfold P U
    rw [Finset.sum_filter, Finset.sum_product, ← energy, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => fibre L (D*s) ‖T F s‖
  have right : (∑ p ∈ P, ‖T G p.2‖^2) ≤ g D * ((m : ℝ) * G.card) := by
    unfold P U
    rw [Finset.sum_filter, Finset.sum_product_right, ← energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have swap (s : ZMod m) : D*s + L*t = L*t + D*s := add_comm _ _
    simp only [r, swap]
    exact fibre D (L*t) ‖T G t‖
  have bound : ‖∑ p ∈ P, W p * V (q p)‖ ≤
      (∑ p ∈ P, ‖T F p.1‖ * ‖T G p.2‖) * K := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_mul]
    unfold W
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb (q p)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change ‖∑ x, ∑ j, f x j‖ ^ 2 ≤ K^2 * g D * g L * F.card * G.card
  refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
  have scaled : (m : ℝ) * ‖∑ x, ∑ j, f x j‖ = ‖∑ p ∈ P, W p * V (q p)‖ := by
    rw [← Complex.norm_natCast, ← norm_mul, total]
  rw [← mul_pow, scaled]
  refine (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans ?_
  rw [mul_pow]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p => ‖T F p.1‖) (fun p => ‖T G p.2‖)
  have both := mul_le_mul left right (by positivity) (by unfold g; positivity)
  exact (mul_le_mul_of_nonneg_right (cs.trans both) (sq_nonneg K)).trans_eq (by ring)
