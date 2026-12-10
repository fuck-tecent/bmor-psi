import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2L
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A5

/-!
# Proposition 11.10 main-term block (`Blk1110A`) for shifted primes

Combines Steps 1--6 (`Prop1110A1`, `Prop1110A2U`, `Prop1110A2L`, `Prop1110A5`) with
`Euler.blkEuler_proof` to yield `blk1110A_of : Prop118Stmt → Blk1110A`.
-/

namespace KcSatheShift

noncomputable section

theorem blk1110A_of (h118 : Prop118Stmt) : Blk1110A :=
  blk1110A_of_blocks (blkA1_of h118) blkA2U_proof blkA2L_proof
    (blkA5_of blkEuler_proof) blkEuler_proof

end

end KcSatheShift
