import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthSiegelZeroCompensationExceptionalExponentTradeoff : (letI := Classical.propDecidable;
∀ (X θ C₁ C₂ E_val : ℝ),
  2 ≤ X → ((1 : ℝ) / 2) ≤ θ → θ ≤ ((3 : ℝ) / 4) → 0 ≤ C₁ → 0 ≤ C₂ →
  (E_val ≤ C₁ * (X ^ (2 * θ - 1)) ∨ E_val ≤ C₂ * (X ^ ((1 : ℝ) / 2))) →
  E_val ≤ max C₁ C₂ * (X ^ ((1 : ℝ) / 2))) := by
  intro X θ C₁ C₂ E_val hX hθlo hθhi hC₁ hC₂ hE
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hXnonneg : (0 : ℝ) ≤ X := by linarith
  have hexp : 2 * θ - 1 ≤ (1 : ℝ) / 2 := by linarith
  have hpow : X ^ (2 * θ - 1) ≤ X ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hXone hexp
  have hpowzero : 0 ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hXnonneg _
  rcases hE with hE | hE
  · exact hE.trans ((mul_le_mul_of_nonneg_left hpow hC₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpowzero))
  · exact hE.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpowzero)
