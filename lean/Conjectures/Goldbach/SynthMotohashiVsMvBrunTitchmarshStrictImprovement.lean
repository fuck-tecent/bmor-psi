import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthMotohashiVsMvBrunTitchmarshStrictImprovement : (letI := Classical.propDecidable;
∀ θ : ℝ, 0 < θ → θ < 1 → 2 / (1 - θ) - 16 / (8 - 3 * θ) = 10 * θ / ((1 - θ) * (8 - 3 * θ)) ∧ 16 / (8 - 3 * θ) < 2 / (1 - θ) ∧ (16 / (8 - 3 * θ)) / (2 / (1 - θ)) = 1 - 5 * θ / (8 - 3 * θ)) := by
  let _ := Classical.propDecidable
  intro θ h0 h1
  have h1m : 0 < 1 - θ := by linarith
  have h8m : 0 < 8 - 3 * θ := by linarith
  have hdiff : 2 / (1 - θ) - 16 / (8 - 3 * θ) = 10 * θ / ((1 - θ) * (8 - 3 * θ)) := by
    rw [div_sub_div _ _ h1m.ne' h8m.ne']
    congr 1
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · have hpos : 0 < 10 * θ / ((1 - θ) * (8 - 3 * θ)) := by positivity
    linarith
  · field_simp [h1m.ne', h8m.ne']
    ring
