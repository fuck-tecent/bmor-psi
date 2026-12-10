import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSaving
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingGap
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.ProgressionFiber

/- Source: KcDeviationGlobalFormV2.Core.DeviationPowerSaving, goldbach-proofs at b186280b, under the repository license. -/

namespace Goldbach.GlobalDeviation

open Goldbach

theorem deviation_power_saving (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((deviationSet σ X).card : ℝ) ≤ C * (X : ℝ) ^ ((49 : ℝ) / 100) := by
  exact dyadic_power_saving_of_interfaces σ hσ (ps_signed_gap_of σ hσ)
    (threshold_progression_fiber_of σ hσ ps_log_budget_of) H

end Goldbach.GlobalDeviation
