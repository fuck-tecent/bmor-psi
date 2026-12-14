import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S53
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw53
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 1508 20 (leavesH 114998 0 26 29 344996
    (hsOf Pilot.Q53.rs) Pilot.S53.l53)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 518616) (u := 754) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1404 20 (leavesH 114998 754 26 27 344996
    (hsOf Pilot.Q53.rs) Pilot.S53.l53)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 518616) (u := 702) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw53
