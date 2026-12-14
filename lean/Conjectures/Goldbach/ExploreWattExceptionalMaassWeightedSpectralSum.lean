import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.ExploreWattExceptionalMaassWeightedSpectralSum : (letI := Classical.propDecidable;
∀ (J : Finset ℕ) (a θ : ℕ → ℝ) (T θ₀ : ℝ),
  2 ≤ T → 0 ≤ θ₀ → θ₀ ≤ ((7 : ℝ) / 64) →
  (∀ j ∈ J, 0 ≤ a j ∧ 0 ≤ θ j ∧ θ j ≤ θ₀) →
  ((∑ j ∈ J, a j * (T ^ (2 * θ j))) ≤ (T ^ (2 * θ₀)) * (∑ j ∈ J, a j)) ∧
  ((T ^ (2 * θ₀)) * (∑ j ∈ J, a j) ≤ (T ^ ((7 : ℝ) / 32)) * (∑ j ∈ J, a j))) := by
  intro J a θ T θ₀ hT hθ₀ hbound h
  have hbase : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hsum : 0 ≤ ∑ j ∈ J, a j := by
    exact Finset.sum_nonneg fun j hj => (h j hj).1
  constructor
  · calc
      (∑ j ∈ J, a j * (T ^ (2 * θ j))) ≤ ∑ j ∈ J, a j * (T ^ (2 * θ₀)) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (h j hj).1
        apply Real.rpow_le_rpow_of_exponent_le hbase
        exact mul_le_mul_of_nonneg_left (h j hj).2.2 (by norm_num)
      _ = (T ^ (2 * θ₀)) * (∑ j ∈ J, a j) := by
        rw [← Finset.sum_mul, mul_comm]
  · apply mul_le_mul_of_nonneg_right _ hsum
    apply Real.rpow_le_rpow_of_exponent_le hbase
    linarith
