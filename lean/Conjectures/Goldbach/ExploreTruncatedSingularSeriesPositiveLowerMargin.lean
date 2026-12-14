import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreTruncatedSingularSeriesPositiveLowerMargin : (letI := Classical.propDecidable;
∀ (C₂ ε S_exact S_trunc : ℝ),
  0 < C₂ → 0 < ε → ε < 2 →
  2 * C₂ ≤ S_exact →
  |S_trunc - S_exact| ≤ ε * C₂ →
  (2 - ε) * C₂ ≤ S_trunc ∧ 0 < (2 - ε) * C₂) := by
  intro C₂ ε S_exact S_trunc hC hε hε₂ h_exact h_error
  have h_lower : -(ε * C₂) ≤ S_trunc - S_exact :=
    (abs_le.mp h_error).1
  constructor
  · nlinarith
  · exact mul_pos (sub_pos.mpr hε₂) hC
