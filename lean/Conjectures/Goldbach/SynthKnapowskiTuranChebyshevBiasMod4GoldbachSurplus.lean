import Mathlib

theorem Conjectures.Goldbach.SynthKnapowskiTuranChebyshevBiasMod4GoldbachSurplus : (letI := Classical.propDecidable;
∀ (X P₁ P₃ c : ℝ), 8 ≤ X → 0 < c → let Δ := P₃ - P₁; ((P₁ ^ 2 + P₃ ^ 2) - 2 * P₁ * P₃ = Δ ^ 2 ∧ 0 ≤ (P₁ ^ 2 + P₃ ^ 2) - 2 * P₁ * P₃) ∧ (c * Real.sqrt X / Real.log X ≤ |Δ| → c ^ 2 * X / (Real.log X) ^ 2 ≤ (P₁ ^ 2 + P₃ ^ 2) - 2 * P₁ * P₃)) := by
  letI := Classical.propDecidable
  intro X P₁ P₃ c hX hc
  dsimp only
  constructor
  · constructor
    · ring
    · nlinarith [sq_nonneg (P₃ - P₁)]
  · intro h
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have hX0 : (0 : ℝ) < X := by linarith
    have h1 : 0 ≤ c * Real.sqrt X / Real.log X := by positivity
    have hsq : (c * Real.sqrt X / Real.log X) ^ 2 = c ^ 2 * X / (Real.log X) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hX0.le]
    have hmain := pow_le_pow_left₀ h1 h 2
    rw [hsq, sq_abs] at hmain
    calc c ^ 2 * X / (Real.log X) ^ 2 ≤ (P₃ - P₁) ^ 2 := hmain
      _ = (P₁ ^ 2 + P₃ ^ 2) - 2 * P₁ * P₃ := by ring
