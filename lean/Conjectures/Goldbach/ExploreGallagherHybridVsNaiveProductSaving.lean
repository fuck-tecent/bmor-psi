import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreGallagherHybridVsNaiveProductSaving : (letI := Classical.propDecidable;
∀ (N Q T : ℝ), 1 ≤ N → 1 ≤ Q → 1 ≤ T →
  ((N + Q ^ 2) * (1 + T) - (N + Q ^ 2 * T) = N * T + Q ^ 2) ∧
  (2 ≤ N * T + Q ^ 2) ∧
  (N + Q ^ 2 * T < (N + Q ^ 2) * (1 + T))) := by
  intro N Q T hN hQ hT
  have hNT : 1 ≤ N * T := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hT)]
  have hQ2 : 1 ≤ Q ^ 2 := by
    nlinarith [sq_nonneg (Q - 1)]
  have hsum : 2 ≤ N * T + Q ^ 2 := by
    nlinarith
  have hid : (N + Q ^ 2) * (1 + T) - (N + Q ^ 2 * T) = N * T + Q ^ 2 := by
    ring
  refine ⟨hid, hsum, ?_⟩
  nlinarith [hid, hsum]
