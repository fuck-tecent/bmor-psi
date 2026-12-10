import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingShell
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingTypeI
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingBoxes
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingRows
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingProgressions

/- Source: KcDeviationGlobalFormV2.Core.PowerSaving, goldbach-proofs at b186280b, under the repository license. -/

namespace Goldbach.GlobalDeviation

open Goldbach

theorem dyadic_power_saving_of_interfaces (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hGap : ps_signed_gap σ) (hFiber : ps_progression_fiber σ)
    (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((deviationSet σ X).card : ℝ) ≤ C * (X : ℝ) ^ ((49 : ℝ) / 100) := by
  have hLog : ps_log_budget := ps_log_budget_of
  have hDiv : ps_divisor_budget := ps_divisor_budget_of
  have hGeom : ps_interval_geom := ps_interval_geom_of
  have hWeights : ps_model_weights := ps_model_weights_of
  have hArc : ps_arc_bounds := ps_arc_bounds_of hLog hWeights
  have hShell : ps_shell_mass σ := ps_shell_mass_of hσ hLog hWeights hGap
  have hDiscard : ps_box_discard := ps_box_discard_of hLog hDiv hGeom
  have hBox : ps_box_package σ :=
    ps_box_package_of hLog hDiv hGeom ps_hb_boxes_of hDiscard hShell
  have hGood : ps_good_piece σ := ps_good_piece_of hBox hArc
  have hCommon : ps_common_quotients σ := ps_common_quotients_of hDiv
  obtain ⟨C, hC, h⟩ := ps_target_of hLog hDiv hCommon hShell hGood hFiber H
  refine ⟨C, hC, fun X hX => ?_⟩
  have hX' := h X hX
  have he : (1 / 2 - c₀ : ℝ) = (49 : ℝ) / 100 := by norm_num [c₀]
  rwa [he] at hX'

end Goldbach.GlobalDeviation
