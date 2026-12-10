import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Interface
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Fiber
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Transfer
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Reduction

/-! Block B-Min: Proposition 3.4 (the minor arcs), assembled from the fiber equidistribution,
the removal of the bad states, the moment transfer, the moment contraction and the reduction. -/

namespace KcThm26

theorem prop34 : Prop34Stmt :=
  MinRed.prop34_of_split (minBad_of_fiber fiberEqui) (minTransfer_of_fiber fiberEqui) minContr

end KcThm26
