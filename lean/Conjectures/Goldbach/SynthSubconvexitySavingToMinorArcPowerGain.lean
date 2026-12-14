import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthSubconvexitySavingToMinorArcPowerGain : (letI := Classical.propDecidable;
∀ (T C θ S : ℝ),
  16 ≤ T → 0 ≤ C → ((13 : ℝ) / 84) ≤ θ → θ ≤ ((1 : ℝ) / 6) →
  |S| ≤ C * (T ^ θ) →
  (|S| / (T ^ ((1 : ℝ) / 4)) ≤ C * (T ^ (-(((1 : ℝ) / 4) - θ)))) ∧
  (C * (T ^ (-(((1 : ℝ) / 4) - θ))) ≤ C * (T ^ (-((1 : ℝ) / 12))))) := by
  intro T C θ S hT hC hθlo hθhi hS
  have hTpos : 0 < T := by linarith
  have hTnonneg : 0 ≤ T := le_of_lt hTpos
  have hTbase : 1 ≤ T := by linarith
  have hden : 0 < T ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hTpos _
  constructor
  · apply (div_le_iff₀ hden).2
    calc
      |S| ≤ C * (T ^ θ) := hS
      _ = (C * (T ^ (-(((1 : ℝ) / 4) - θ)))) * (T ^ ((1 : ℝ) / 4)) := by
        rw [mul_assoc, ← Real.rpow_add hTpos]
        congr 2
        ring
  · apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow_of_exponent_le hTbase
    linarith
