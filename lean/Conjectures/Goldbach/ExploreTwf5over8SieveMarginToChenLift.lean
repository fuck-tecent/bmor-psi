import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreTwf5over8SieveMarginToChenLift : (letI := Classical.propDecidable;
∀ α : ℝ, 0 < α → α < 1 / 4 → (Real.log (((5 : ℝ) / 8) / α - 1) - Real.log (((1 : ℝ) / 2) / α - 1) = Real.log (1 + 1 / (4 * (1 - 2 * α)))) ∧ 0 < Real.log (1 + 1 / (4 * (1 - 2 * α))) ∧ (α = 1 / 6 → Real.log (1 + 1 / (4 * (1 - 2 * α))) = Real.log (11 / 8))) := by
  intro a ha hquarter
  have hsmall : 0 < ((1 : ℝ) / 2) / a - 1 :=
    sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith))
  have hlarge : 0 < ((5 : ℝ) / 8) / a - 1 :=
    sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith))
  have hden : 0 < 1 - 2 * a := by linarith
  have ratio : (((5 : ℝ) / 8) / a - 1) / (((1 : ℝ) / 2) / a - 1) =
      1 + 1 / (4 * (1 - 2 * a)) := by
    apply (div_eq_iff hsmall.ne').mpr
    have hflip : (1 - a * 2) ≠ 0 := by linarith
    field_simp [ha.ne', hden.ne', hflip]
    ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_div hlarge.ne' hsmall.ne', ratio]
  · apply Real.log_pos
    have : 0 < 1 / (4 * (1 - 2 * a)) := by positivity
    linarith
  · rintro rfl
    congr 1
    norm_num
