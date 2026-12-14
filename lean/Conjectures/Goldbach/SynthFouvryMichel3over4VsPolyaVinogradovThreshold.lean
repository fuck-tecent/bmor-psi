import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthFouvryMichel3over4VsPolyaVinogradovThreshold : (letI := Classical.propDecidable;
∀ (γ α β : ℝ), α + β = γ →
  ((1 - 2 * γ) / 6 ≤ max (-β) ((1 : ℝ) / 4 - α / 2)) ∧
  (max (-β) ((1 : ℝ) / 4 - α / 2) = (1 - 2 * γ) / 6 ↔
    α = (4 * γ + 1) / 6 ∧ β = (2 * γ - 1) / 6)) := by
  intro γ α β hsum
  have hl := le_max_left (-β) ((1 : ℝ) / 4 - α / 2)
  have hr := le_max_right (-β) ((1 : ℝ) / 4 - α / 2)
  constructor
  · linarith
  · constructor
    · intro hmax
      constructor <;> linarith
    · rintro ⟨ha, hb⟩
      have hleft : -β = (1 - 2 * γ) / 6 := by linarith
      have hright : (1 : ℝ) / 4 - α / 2 = (1 - 2 * γ) / 6 := by linarith
      rw [hleft, hright, max_self]
