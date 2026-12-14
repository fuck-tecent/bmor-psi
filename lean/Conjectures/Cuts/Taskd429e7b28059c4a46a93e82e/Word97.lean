import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S97
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw97
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2880 20 (leavesH 62285 0 48 30 186856
    (hsOf Pilot.Q97.rs) Pilot.S97.l97)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 280893) (u := 1440) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2592 20 (leavesH 62285 1440 48 27 186856
    (hsOf Pilot.Q97.rs) Pilot.S97.l97)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 280893) (u := 1296) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw97
