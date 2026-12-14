import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthGallagherHybridLargeSieveUnitCoefficientCeiling : (letI := Classical.propDecidable;
∀ (I F : Finset ℕ) (a S : ℕ → ℂ) (N Q T : ℝ),
  1 ≤ N → 1 ≤ Q → 1 ≤ T → (I.card : ℝ) ≤ N → Q ^ 2 * T ≤ N →
  (∀ n ∈ I, ‖a n‖ ≤ 1) →
  (∑ j ∈ F, ‖S j‖ ^ 2) ≤ (N + Q ^ 2 * T) * (∑ n ∈ I, ‖a n‖ ^ 2) →
  ((∑ j ∈ F, ‖S j‖ ^ 2) ≤ 2 * (N ^ 2)) ∧
  ((∑ j ∈ F, ‖S j‖) ^ 2 ≤ 2 * (F.card : ℝ) * (N ^ 2))) := by
  classical
  intro I F a S N Q T hN hQ hT hI hQT ha hS
  have hN0 : 0 ≤ N := by linarith
  have hA0 : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := by
    exact Finset.sum_nonneg fun n hn => sq_nonneg _
  have hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ N := by
    calc
      (∑ n ∈ I, ‖a n‖ ^ 2) ≤ ∑ n ∈ I, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have h := ha n hn
        have h0 := norm_nonneg (a n)
        nlinarith
      _ = (I.card : ℝ) := by simp
      _ ≤ N := hI
  have hB : (∑ j ∈ F, ‖S j‖ ^ 2) ≤ 2 * (N ^ 2) := by
    calc
      (∑ j ∈ F, ‖S j‖ ^ 2) ≤
          (N + Q ^ 2 * T) * (∑ n ∈ I, ‖a n‖ ^ 2) := hS
      _ ≤ (2 * N) * (∑ n ∈ I, ‖a n‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hA0
        linarith
      _ ≤ (2 * N) * N := by
        exact mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 2 * (N ^ 2) := by ring
  have hC : (∑ j ∈ F, ‖S j‖) ^ 2 ≤
      (F.card : ℝ) * (∑ j ∈ F, ‖S j‖ ^ 2) := by
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖S j‖))
  constructor
  · exact hB
  · calc
      (∑ j ∈ F, ‖S j‖) ^ 2 ≤
          (F.card : ℝ) * (∑ j ∈ F, ‖S j‖ ^ 2) := hC
      _ ≤ (F.card : ℝ) * (2 * (N ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 2 * (F.card : ℝ) * (N ^ 2) := by ring
