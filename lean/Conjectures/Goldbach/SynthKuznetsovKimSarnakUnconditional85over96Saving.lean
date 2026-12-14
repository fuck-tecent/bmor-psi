import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthKuznetsovKimSarnakUnconditional85over96Saving : (letI := Classical.propDecidable;
∀ (X θ : ℝ), 16 ≤ X → 0 ≤ θ → θ ≤ ((7 : ℝ) / 64) →
  ((X ^ ((2 : ℝ) / 3)) * (X ^ (2 * θ)) = X ^ (((2 : ℝ) / 3) + 2 * θ)) ∧
  (X ^ (((2 : ℝ) / 3) + 2 * θ) ≤ X ^ ((85 : ℝ) / 96)) ∧
  (X ^ ((85 : ℝ) / 96) < X) ∧
  (X ^ ((85 : ℝ) / 96) = X * (X ^ (-((11 : ℝ) / 96))))) := by
  intro X θ hX hθ hθmax
  have hXpos : 0 < X := by linarith
  have hXnonneg : 0 ≤ X := le_of_lt hXpos
  have hXone : 1 ≤ X := by linarith
  have hXgtone : 1 < X := by linarith
  have hexp : ((2 : ℝ) / 3) + 2 * θ ≤ ((85 : ℝ) / 96) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.rpow_add hXpos _ _).symm
  · exact Real.rpow_le_rpow_of_exponent_le hXone hexp
  · calc
      X ^ ((85 : ℝ) / 96) < X ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hXgtone (by norm_num)
      _ = X := Real.rpow_one X
  · calc
      X ^ ((85 : ℝ) / 96) = X ^ ((1 : ℝ) + -((11 : ℝ) / 96)) := by norm_num
      _ = X ^ (1 : ℝ) * X ^ (-((11 : ℝ) / 96)) := Real.rpow_add hXpos _ _
      _ = X * X ^ (-((11 : ℝ) / 96)) := by rw [Real.rpow_one]
