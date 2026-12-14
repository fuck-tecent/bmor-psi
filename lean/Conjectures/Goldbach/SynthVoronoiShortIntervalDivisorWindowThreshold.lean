import Mathlib

theorem Conjectures.Goldbach.SynthVoronoiShortIntervalDivisorWindowThreshold :
    (letI := Classical.propDecidable;
∀ (X H γ_E C_V Δ_diff : ℝ), 2 ≤ X → 0 < H → H ≤ X → 0 ≤ γ_E → 0 < C_V → |Δ_diff| ≤ 2 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X) → let M_D : ℝ → ℝ := fun x => x * (Real.log x + 2 * γ_E - 1); (H * (Real.log X + 2 * γ_E) ≤ M_D (X + H) - M_D X ∧ M_D (X + H) - M_D X ≤ H * (Real.log (X + H) + 2 * γ_E)) ∧ (4 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X) / Real.log X < H → (1 / 2) * H * Real.log X < M_D (X + H) - M_D X + Δ_diff)) := by
  intro X H γ_E C_V Δ_diff hX hH hHX hγ hCV hΔ
  dsimp only
  have hXpos : 0 < X := by linarith
  have hXHpos : 0 < X + H := by linarith
  have hlog_lb : H ≤ (X + H) * (Real.log (X + H) - Real.log X) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hXpos hXHpos)
    rw [Real.log_div hXpos.ne' hXHpos.ne'] at h1
    have h2 : (X + H) * (Real.log X - Real.log (X + H)) ≤ (X + H) * (X / (X + H) - 1) :=
      mul_le_mul_of_nonneg_left h1 hXHpos.le
    have h3 : (X + H) * (X / (X + H) - 1) = -H := by
      field_simp [hXHpos.ne']
      ring
    linarith
  have hlog_ub : X * (Real.log (X + H) - Real.log X) ≤ H := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hXHpos hXpos)
    rw [Real.log_div hXHpos.ne' hXpos.ne'] at h1
    have h2 : X * (Real.log (X + H) - Real.log X) ≤ X * ((X + H) / X - 1) :=
      mul_le_mul_of_nonneg_left h1 hXpos.le
    have h3 : X * ((X + H) / X - 1) = H := by
      field_simp [hXpos.ne']
      ring
    linarith
  have hlow : H * (Real.log X + 2 * γ_E) ≤
      (X + H) * (Real.log (X + H) + 2 * γ_E - 1) - X * (Real.log X + 2 * γ_E - 1) := by
    linarith
  have hhigh : (X + H) * (Real.log (X + H) + 2 * γ_E - 1) - X * (Real.log X + 2 * γ_E - 1) ≤
      H * (Real.log (X + H) + 2 * γ_E) := by
    linarith
  refine ⟨⟨hlow, hhigh⟩, ?_⟩
  intro hHgt
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hmul : 4 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X) < H * Real.log X := by
    rwa [div_lt_iff₀ hlogX_pos] at hHgt
  have hΔ_lb : -(2 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X)) ≤ Δ_diff :=
    (abs_le.mp hΔ).1
  have hγ_nonneg : 0 ≤ 2 * H * γ_E := by positivity
  linarith
