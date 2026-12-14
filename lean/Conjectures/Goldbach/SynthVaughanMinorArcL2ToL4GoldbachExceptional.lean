import Mathlib

theorem Conjectures.Goldbach.SynthVaughanMinorArcL2ToL4GoldbachExceptional : (letI := Classical.propDecidable;
∀ (M_grid : Finset ℕ) (w : ℕ → ℝ) (S : ℕ → ℂ) (X A C_inf C₂ : ℝ),
  16 ≤ X → 0 < A → 0 ≤ C_inf → 0 ≤ C₂ →
  (∀ j ∈ M_grid, 0 ≤ w j ∧ ‖S j‖ ≤ C_inf * X * ((Real.log X) ^ (-A))) →
  (∑ j ∈ M_grid, w j * ‖S j‖ ^ 2) ≤ C₂ * X * Real.log X →
  (∑ j ∈ M_grid, w j * ‖S j‖ ^ 4) ≤
    (C_inf ^ 2) * C₂ * (X ^ 3) * ((Real.log X) ^ (1 - 2 * A))) := by
  classical
  intro M w S X A C D hX hA hC hD hw hL2
  let B := C * X * Real.log X ^ (-A)
  have hXp : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hB : 0 ≤ B := by positivity
  calc
    (∑ j ∈ M, w j * ‖S j‖ ^ 4) ≤ ∑ j ∈ M, B ^ 2 * (w j * ‖S j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have ⟨hn, hbj⟩ := hw j hj
      have hs : ‖S j‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbj _
      calc
        _ = ‖S j‖ ^ 2 * (w j * ‖S j‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ B ^ 2 * (D * X * Real.log X) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    _ = _ := by
      have hp : Real.log X ^ (1 - 2 * A) = Real.log X * (Real.log X ^ (-A)) ^ 2 := by
        rw [show 1 - 2 * A = 1 + (-A) * (2 : ℕ) by push_cast; ring,
          Real.rpow_add hl, Real.rpow_mul hl.le, Real.rpow_natCast, Real.rpow_one]
      rw [hp]
      dsimp [B]
      ring
