import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNR2
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNR3
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNR4
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNR5
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNR6
noncomputable section
namespace MarkerConst.Numeric

lemma row1 : entry 1 = 1 := by norm_num [entry,term,C,ν]

theorem lower : 1124910 / (10:ℝ)^9 ≤ total := by
  rw [total]
  norm_num [Finset.sum_range_succ]
  linarith only [row1,row2,row3,row4,row5,row6]

end MarkerConst.Numeric

theorem MarkerConst.numeric_goal : MarkerConst.Goal := by
  unfold MarkerConst.Goal
  exact le_trans (by norm_num) MarkerConst.Numeric.lower
