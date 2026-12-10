import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.L93
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SabsPrim

/-!
# Proposition 3.4 with the weight `h` (minor arcs) from the Section 5 blocks

Blocks 1 (`excise_shift`), 2 (`lem93ShiftAbs`, `sabsPrim`) and 3 (`sdSum`) are proved in this
directory; the remaining premises are the frozen statements of Defs.
-/

namespace KcShiftTII
namespace C2Red

theorem prop34h_of_section5 (hbad : MinBadShiftStmt) (htr : MinTransferShiftStmt)
    (hctr : MinContrShiftStmt) (h51 : Lem51Stmt) (h52 : Lem52Stmt) : Prop34hStmt :=
  prop34h_of_blocks_red excise_shift lem93ShiftAbs sabsPrim hbad htr hctr h51 h52

end C2Red
end KcShiftTII
