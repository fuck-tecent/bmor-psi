import Mathlib


theorem Conjectures.Goldbach.SynthB48HoheiselBhpPrimeGapHierarchyBlocks : (letI := Classical.propDecidable;
((1 : ℝ) / 2 < (21 : ℝ) / 40 ∧ (21 : ℝ) / 40 < (7 : ℝ) / 12 ∧ (7 : ℝ) / 12 < (5 : ℝ) / 8 ∧ (5 : ℝ) / 8 < 1 - (1 : ℝ) / 33000) ∧
(∀ (Y theta : ℝ), 2 ≤ Y → (1 : ℝ) / 2 < theta → theta < 1 →
  ((1 : ℝ) / 2) * Y ^ (1 - theta) - 1 < ((Nat.floor (Y / (2 * Y ^ theta)) : ℕ) : ℝ))) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro Y θ hY h1 h2
  have hY0 : 0 < Y := by linarith
  have e : Y / (2 * Y ^ θ) = (1 / 2) * Y ^ (1 - θ) := by
    rw [Real.rpow_sub hY0, Real.rpow_one]
    ring
  rw [e]
  exact Nat.sub_one_lt_floor _
