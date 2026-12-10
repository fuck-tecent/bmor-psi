import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Spec
import Conjectures.Goldbach.KcOmegaSatheTarget.Euler
import Conjectures.Goldbach.KcOmegaSatheTarget.Convert
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W

/-! Assembly of the frozen statement from the three remaining blocks (KOM). -/

namespace KcSatheTarget

theorem frozen_of_parts (hW : Blk1110W) (hA : Blk1110A) (hU : Blk1110U) : FrozenStmt :=
  convert_proof blkEuler_proof
    (main_of_decomp_proof blkEuler_proof (blkDecomp_of_1110 (blk1110All_of_parts hW hA hU)))

theorem frozen_of_AU (hA : Blk1110A) (hU : Blk1110U) : FrozenStmt :=
  frozen_of_parts blk1110W_proof hA hU

end KcSatheTarget
