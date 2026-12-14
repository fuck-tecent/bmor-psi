import Mathlib

theorem Conjectures.Goldbach.GranvilleExceptionalBlockPairing : (by
  classical
  exact ∀ (r n k : ℕ) (B R δ V T : ℝ) (p : Fin r → ℝ) (s : Fin n → Fin r)
    (x y : Fin n → ℝ) (z : Fin n → ℂ),
    0 < r → 0 < n → 0 < k → 0 < B → 0 ≤ R → 0 ≤ δ → 0 ≤ V → 0 ≤ T →
    (∀ i, 0 ≤ p i) → (∑ i, p i ^ (2 * k)) ≤ (r : ℝ) * B ^ (2 * k) →
    (∀ E : Finset (Fin r),
      ((Finset.univ.filter (fun j => s j ∈ E)).card : ℝ) ≤
        (n : ℝ) * ((E.card : ℝ) / (r : ℝ) + δ)) →
    (∑ j, x j ^ 2) ≤ (n : ℝ) * V → (∑ j, y j ^ 2) ≤ (n : ℝ) * V →
    (∀ j, ‖z j‖ ≤ T) →
    (∀ j, p (s j) ≤ Real.exp 1 * B → ‖z j‖ ≤ R * |x j| * |y j|) →
    (∑ j, ‖z j‖) ≤ (n : ℝ) *
      (R * V + T * (Real.exp (-(2 * (k : ℝ))) + δ))) := by
  classical
  intro r n k B R δ V T p s x y z hr hn hk hB hR hδ hV hT hp hm hs hx hy hz hg
  let E := Finset.univ.filter fun i => Real.exp 1 * B < p i
  have he : (E.card : ℝ) / r ≤ Real.exp (-(2 * (k : ℝ))) := by
    have a : (E.card : ℝ) * (Real.exp 1 * B) ^ (2*k) ≤ (r : ℝ) * B ^ (2*k) := by
      calc
        _ = ∑ _i ∈ E, (Real.exp 1 * B) ^ (2*k) := by simp
        _ ≤ ∑ i ∈ E, p i ^ (2*k) := Finset.sum_le_sum fun i hi =>
          pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2.le _
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun i _ _ => pow_nonneg (hp i) (2*k))).trans hm
    rw [mul_pow, ← mul_assoc] at a
    have a' := le_of_mul_le_mul_right a (by positivity : 0 < B ^ (2*k))
    rw [← Real.exp_nat_mul] at a'
    push_cast at a'
    rw [mul_one] at a'
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact a'
  have hcnt := (hs E).trans (mul_le_mul_of_nonneg_left (add_le_add_left he δ) (Nat.cast_nonneg n))
  calc
    _ ≤ ∑ j, (R / 2 * (x j ^ 2 + y j ^ 2) + if s j ∈ E then T else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · exact (hz j).trans (le_add_of_nonneg_left (by positivity))
      · have hj : p (s j) ≤ Real.exp 1 * B := le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
        rw [add_zero]
        apply (hg j hj).trans
        have m := sq_nonneg (|x j| - |y j|)
        rw [sub_sq, sq_abs, sq_abs] at m
        nlinarith [mul_nonneg hR m]
    _ = R / 2 * ((∑ j, x j ^ 2) + ∑ j, y j ^ 2) +
        ((Finset.univ.filter (fun j => s j ∈ E)).card : ℝ) * T := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ R/2)
      have h₂ := mul_le_mul_of_nonneg_right hcnt hT
      linarith
