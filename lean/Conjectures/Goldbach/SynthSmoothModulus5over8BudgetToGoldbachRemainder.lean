import Mathlib


theorem Conjectures.Goldbach.SynthSmoothModulus5over8BudgetToGoldbachRemainder : (letI := Classical.propDecidable;
∀ (X ρ₀ c_main C₁ C₂ A M R₁ R₂ : ℝ), 4 ≤ X → 0 < ρ₀ → 0 < c_main → 0 ≤ C₁ → 0 ≤ C₂ → 2 < A → ρ₀ * c_main * X / (Real.log X) ^ (2 : ℝ) ≤ M → R₁ ≤ C₁ * X / (Real.log X) ^ A → R₂ ≤ C₂ * X / (Real.log X) ^ A → (2 * (C₁ + C₂)) / (ρ₀ * c_main) ≤ (Real.log X) ^ (A - 2) → (1 / 2) * ρ₀ * c_main * X / (Real.log X) ^ (2 : ℝ) ≤ M - (R₁ + R₂)) := by
  intro X ρ₀ c_main C₁ C₂ A M R₁ R₂ hX hρ hc hC₁ hC₂ hA2 hM h1 h2 h4
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ (2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hQ : 0 < Real.log X ^ (A - 2) := Real.rpow_pos_of_pos hL _
  have hA : Real.log X ^ A = Real.log X ^ (A - 2) * Real.log X ^ (2 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [hA] at h1 h2
  have hk : 2 * (C₁ + C₂) ≤ Real.log X ^ (A - 2) * (ρ₀ * c_main) := by
    rwa [div_le_iff₀ (mul_pos hρ hc)] at h4
  generalize Real.log X ^ (2 : ℝ) = P at *
  generalize Real.log X ^ (A - 2) = Q at *
  have e1 : C₁ * X / (Q * P) + C₂ * X / (Q * P) = ((C₁ + C₂) / Q) * (X / P) := by
    rw [div_mul_div_comm]
    ring
  have e2 : (1 / 2) * ρ₀ * c_main * X / P = (ρ₀ * c_main / 2) * (X / P) := by ring
  have e3 : ρ₀ * c_main * X / P = 2 * ((ρ₀ * c_main / 2) * (X / P)) := by ring
  have hXP : 0 ≤ X / P := (div_pos hX0 hP).le
  have h5 : (C₁ + C₂) / Q ≤ ρ₀ * c_main / 2 := by
    rw [div_le_iff₀ hQ]
    nlinarith [hk]
  have h6 := mul_le_mul_of_nonneg_right h5 hXP
  rw [e2]
  rw [e3] at hM
  linarith
