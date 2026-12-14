import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S103
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw103
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 3060 20 (leavesH 58633 0 51 30 175900
    (hsOf Pilot.Q103.rs) Pilot.S103.l103)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 264422) (u := 1530) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2754 20 (leavesH 58633 1530 51 27 175900
    (hsOf Pilot.Q103.rs) Pilot.S103.l103)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 264422) (u := 1377) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw103
