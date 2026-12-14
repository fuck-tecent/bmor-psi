import Mathlib

theorem Conjectures.Goldbach.ExplorePrimitiveCharacterFamilyL2ToL1Cauchy : (letI := Classical.propDecidable;
∀ (F : Finset ℕ) (S : ℕ → ℂ),
  (∑ j ∈ F, ‖S j‖) ^ 2 ≤ (F.card : ℝ) * (∑ j ∈ F, ‖S j‖ ^ 2)) := by
  intro F S
  simpa using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖S j‖)
