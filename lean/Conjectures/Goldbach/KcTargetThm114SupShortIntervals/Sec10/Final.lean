import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.Main
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Prop1020B
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Upper
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Cases

/-! Final assembly of the strong form of Theorem 1.14 (first assertion). -/

namespace KcThm114

theorem supStrong : SupStrongStmt :=
  supStrong_of_blocks (KcSec10.TypeI.prop1020_of_prop1017A KcSec10.P1017.prop1017A)
    KcSec10.SievePair.sieveUpper

end KcThm114
