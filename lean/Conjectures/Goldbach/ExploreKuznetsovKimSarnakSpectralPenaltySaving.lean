import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreKuznetsovKimSarnakSpectralPenaltySaving : (letI := Classical.propDecidable;
∀ (X θ : ℝ), 16 ≤ X → 0 ≤ θ → θ ≤ ((7 : ℝ) / 64) →
  (1 ≤ X ^ (2 * θ)) ∧
  (X ^ (2 * θ) ≤ X ^ ((7 : ℝ) / 32)) ∧
  (X ^ ((7 : ℝ) / 32) < X) ∧
  (X ^ ((7 : ℝ) / 32) = X * (X ^ (-((25 : ℝ) / 32))))) := by
  intro X θ hX hθ hθupper
  have hXone : 1 ≤ X := by linarith
  have hXstrict : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hθnonneg : 0 ≤ 2 * θ := by linarith
  have hθbound : 2 * θ ≤ (7 : ℝ) / 32 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow hXone hθnonneg
  · exact Real.rpow_le_rpow_of_exponent_le hXone hθbound
  · calc
      X ^ ((7 : ℝ) / 32) < X ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hXstrict (by norm_num)
      _ = X := Real.rpow_one X
  · calc
      X ^ ((7 : ℝ) / 32) = X ^ ((1 : ℝ) + -((25 : ℝ) / 32)) := by norm_num
      _ = X ^ (1 : ℝ) * X ^ (-((25 : ℝ) / 32)) := Real.rpow_add hXpos _ _
      _ = X * X ^ (-((25 : ℝ) / 32)) := by rw [Real.rpow_one]
