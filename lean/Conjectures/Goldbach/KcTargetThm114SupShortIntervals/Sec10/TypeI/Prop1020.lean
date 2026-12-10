import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Assembly
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeII
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem1019
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Upper

/-! Block (c) (owner KTc): Proposition 10.20 from the Type I statement and Proposition 10.17
(in the form `Prop1017AStmt`). -/

namespace KcSec10.TypeI

theorem prop1020_of_typeI (hI : TypeIStmt) (h17 : KcThm114.Prop1017AStmt) :
    KcThm114.Prop1020Stmt :=
  prop1020_of_parts hI (typeIICells_of_lem1019 (KcSec10.Bil.lem1019_of h17))
    KcSec10.SievePair.sieveUpper

end KcSec10.TypeI
