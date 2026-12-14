import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S79
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw79
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2262 20 (leavesH 76675 0 39 29 230027
    (hsOf Pilot.Q79.rs) Pilot.S79.l79)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 345790) (u := 1131) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2106 20 (leavesH 76675 1131 39 27 230027
    (hsOf Pilot.Q79.rs) Pilot.S79.l79)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 345790) (u := 1053) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw79
