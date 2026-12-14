import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S71
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw71
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2030 20 (leavesH 85435 0 35 29 256306
    (hsOf Pilot.Q71.rs) Pilot.S71.l71)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 385294) (u := 1015) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1890 20 (leavesH 85435 1015 35 27 256306
    (hsOf Pilot.Q71.rs) Pilot.S71.l71)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 385294) (u := 945) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw71
