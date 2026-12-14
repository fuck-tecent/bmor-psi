import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExplorePhragmenLindelofBourgainVsWeylStripGain : (letI := Classical.propDecidable;
∀ (σ : ℝ), ((1 : ℝ) / 2) ≤ σ → σ < 1 →
  (2 * ((13 : ℝ) / 84) * (1 - σ) = ((13 : ℝ) / 42) * (1 - σ)) ∧
  (2 * ((1 : ℝ) / 6) * (1 - σ) - 2 * ((13 : ℝ) / 84) * (1 - σ) = ((1 : ℝ) / 42) * (1 - σ)) ∧
  (0 < ((1 : ℝ) / 42) * (1 - σ))) := by
  intro σ hσ hlt
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · exact mul_pos (by norm_num) (sub_pos.mpr hlt)
