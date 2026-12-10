import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Prop1020
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProof

/-! Block (c) (owner KTc3): Proposition 10.20 from Proposition 10.17 alone (`TypeIStmt` proved
in `TypeIProof.lean`). -/

namespace KcSec10.TypeI

theorem prop1020_of_prop1017A (h17 : KcThm114.Prop1017AStmt) : KcThm114.Prop1020Stmt :=
  prop1020_of_typeI typeI h17

end KcSec10.TypeI
