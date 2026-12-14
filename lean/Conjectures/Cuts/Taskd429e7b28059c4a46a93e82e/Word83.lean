import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S83
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw83
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2460 20 (leavesH 73354 0 41 30 220064
    (hsOf Pilot.Q83.rs) Pilot.S83.l83)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 330812) (u := 1230) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2214 20 (leavesH 73354 1230 41 27 220064
    (hsOf Pilot.Q83.rs) Pilot.S83.l83)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 330812) (u := 1107) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw83
