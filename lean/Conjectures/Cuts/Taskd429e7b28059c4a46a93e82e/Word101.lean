import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S101
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw101
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 3000 20 (leavesH 59803 0 50 30 179409
    (hsOf Pilot.Q101.rs) Pilot.S101.l101)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 269697) (u := 1500) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2700 20 (leavesH 59803 1500 50 27 179409
    (hsOf Pilot.Q101.rs) Pilot.S101.l101)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 269697) (u := 1350) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw101
