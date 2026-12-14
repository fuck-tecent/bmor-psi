import Mathlib

theorem Conjectures.Goldbach.SynthBurgessTatuzawaCharacterSumMajorArcClosure :
    (letI := Classical.propDecidable;
∀ (q α δ C₁ C₂ E_reg E_exc : ℝ) (r : ℕ), 2 ≤ q → 2 ≤ r → 1 / 4 + 1 / (4 * (r : ℝ)) < α → 0 < δ → 0 ≤ C₁ → 0 ≤ C₂ → E_reg ≤ C₁ * q ^ (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) → E_exc ≤ C₂ * q ^ (α - δ) → let η := min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ; 0 < η ∧ E_reg + E_exc ≤ (C₁ + C₂) * q ^ (α - η)) := by
  intro q α δ C₁ C₂ E_reg E_exc r hq hr hα hδ hC₁ hC₂ hreg hexc
  dsimp only
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hburg : 0 < α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := by
    have h1 : ((r : ℝ) + 1) / (4 * (r : ℝ)) < α := by
      have heq : (1 : ℝ) / 4 + 1 / (4 * (r : ℝ)) = ((r : ℝ) + 1) / (4 * (r : ℝ)) := by
        field_simp
      linarith
    have h2 : ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) < α / (r : ℝ) := by
      have hdiv := div_lt_div_of_pos_right h1 hr_pos
      have heq : ((r : ℝ) + 1) / (4 * (r : ℝ)) / (r : ℝ) = ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := by
        field_simp
      linarith
    linarith
  refine ⟨lt_min hburg hδ, ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hexp1 : α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) ≤
      α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ := by
    have hmin : min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ ≤
        α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := min_le_left _ _
    have hid : α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) =
        α - (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
      ring
    linarith
  have hexp2 : α - δ ≤ α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ := by
    have hmin : min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ ≤ δ := min_le_right _ _
    linarith
  have hpow1 : q ^ (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) ≤
      q ^ (α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hexp1
  have hpow2 : q ^ (α - δ) ≤
      q ^ (α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hexp2
  have h1 : E_reg ≤ C₁ * q ^ (α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ) :=
    hreg.trans (mul_le_mul_of_nonneg_left hpow1 hC₁)
  have h2 : E_exc ≤ C₂ * q ^ (α - min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ) :=
    hexc.trans (mul_le_mul_of_nonneg_left hpow2 hC₂)
  linarith
