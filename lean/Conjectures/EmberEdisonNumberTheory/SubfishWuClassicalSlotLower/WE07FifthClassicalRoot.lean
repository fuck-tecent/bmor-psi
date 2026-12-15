import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WE07FifthClassicalConsumer

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WE07FifthClassicalRoot.lean
-/


namespace WuTarget.FifthClassicalClosure
open Real Set MeasureTheory Wu2008DoubleSieve SharpMassBalance
open scoped Interval
noncomputable section

theorem fifth_main_original_integral :
    Wu08TerminalAlignment.fifthMain =
      4*(∫ y in a..b, ∫ x in a..y,
        wuLowerCoefficient ((1/2-x-y)/a)/(x*y*(1/2-x-y))) := by
  change fifthPairFlin = _
  rw [FifthActualIntegralRecovery.actual_triangle]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le truncatedSixthLower_parameters.2.1.le] at hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hy.1] at hx
  simpa only [truncatedSixthLowerS, truncatedSixthLowerC, sub_zero, a] using
    ClassicalPositiveBounds.fifth_regular_eq hx.1 hx.2 hy.2

theorem final_target : (33/20 : ℝ) ≤ Wu08TerminalAlignment.fifthMain :=
  fifth_main_lower

theorem final_original_target :
    (33/20 : ℝ) ≤ 4*(∫ y in a..b, ∫ x in a..y,
      wuLowerCoefficient ((1/2-x-y)/a)/(x*y*(1/2-x-y))) := by
  rw [← fifth_main_original_integral]
  exact final_target



end
end WuTarget.FifthClassicalClosure
