import Mathlib

theorem Conjectures.Goldbach.SynthB53ElliottHalberstamBtRatioMonotoneCeiling : (letI := Classical.propDecidable;
∀ (alpha beta : ℝ), 0 < alpha → alpha < beta → beta < 1 →
  let R : ℝ → ℝ := fun t => 2 / (1 - t)
  (R beta - R alpha = 2 * (beta - alpha) / ((1 - alpha) * (1 - beta))) ∧
  (R alpha < R beta) ∧
  (R (1 / 2) = 4 ∧ R (4 / 7) = 14 / 3 ∧ R (3 / 5) = 5)) := by
  intro alpha beta ha hab hb
  have h1 : (0 : ℝ) < 1 - alpha := by linarith
  have h2 : (0 : ℝ) < 1 - beta := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show 2 / (1 - beta) - 2 / (1 - alpha) = 2 * (beta - alpha) / ((1 - alpha) * (1 - beta))
    field_simp
    ring
  · show 2 / (1 - alpha) < 2 / (1 - beta)
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [hab]
  · norm_num
