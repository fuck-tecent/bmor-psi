import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S61
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw61
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 1740 20 (leavesH 99671 0 30 29 299015
    (hsOf Pilot.Q61.rs) Pilot.S61.l61)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 449496) (u := 870) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1620 20 (leavesH 99671 870 30 27 299015
    (hsOf Pilot.Q61.rs) Pilot.S61.l61)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 449496) (u := 810) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw61
