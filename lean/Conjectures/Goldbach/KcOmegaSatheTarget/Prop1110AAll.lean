import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Euler
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2L
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A5

/-! Part (A) of `Blk1110All` (Proposition 11.10, (11.20)) from Proposition 11.8 (KOP). -/

namespace KcSatheTarget

theorem blk1110A_of (h118 : Prop118Stmt) : Blk1110A :=
  blk1110A_of_blocks (blkA1_of h118) blkA2U_proof blkA2L_proof blkA5_proof blkEuler_proof

end KcSatheTarget
