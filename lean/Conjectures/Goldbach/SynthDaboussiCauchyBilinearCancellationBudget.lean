import Mathlib

theorem Conjectures.Goldbach.SynthDaboussiCauchyBilinearCancellationBudget : (letI := Classical.propDecidable;
∀ (K : ℕ) (X δ S : ℝ), 1 ≤ K → 0 < X → 0 < δ → S ^ 2 ≤ (X ^ 2 / (K : ℝ) ^ 2) * ((K : ℝ) + (K : ℝ) * ((K : ℝ) - 1) * δ) → (S / X) ^ 2 ≤ 1 / (K : ℝ) + δ ∧ (1 / δ ≤ (K : ℝ) → |S| / X ≤ Real.sqrt (2 * δ))) := by
  intro K X δ S hK hX hδ hS
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hclear : S ^ 2 * (K : ℝ)^2 ≤ X ^ 2 * (K + K * (K - 1) * δ) := by
    calc
      _ ≤ (X ^ 2 / (K : ℝ)^2 * (K + K * (K - 1) * δ)) * (K : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ = _ := by field_simp
  have hnorm : (S / X)^2 ≤ 1 / (K : ℝ) + δ := by
    calc
      _ ≤ ((K : ℝ) + K * (K - 1) * δ) / (K : ℝ)^2 := by
        rw [div_pow]
        exact (div_le_div_iff₀ (sq_pos_of_pos hX) (sq_pos_of_pos hk)).mpr (by linarith only [hclear])
      _ ≤ _ := by
        field_simp
        nlinarith [mul_nonneg hk.le hδ.le]
  refine ⟨hnorm, fun hδK => ?_⟩
  have hrec : 1 / (K : ℝ) ≤ δ := (div_le_iff₀ hk).mpr
    (by linarith only [(div_le_iff₀ hδ).mp hδK])
  calc
    |S| / X = Real.sqrt ((S/X)^2) := by rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hX]
    _ ≤ Real.sqrt (2*δ) := Real.sqrt_le_sqrt (by linarith)
