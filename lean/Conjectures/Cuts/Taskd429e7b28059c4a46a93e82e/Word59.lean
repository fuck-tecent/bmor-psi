import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S59
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw59
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 1682 20 (leavesH 103113 0 29 29 309339
    (hsOf Pilot.Q59.rs) Pilot.S59.l59)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 465016) (u := 841) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1566 20 (leavesH 103113 841 29 27 309339
    (hsOf Pilot.Q59.rs) Pilot.S59.l59)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 465016) (u := 783) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw59
