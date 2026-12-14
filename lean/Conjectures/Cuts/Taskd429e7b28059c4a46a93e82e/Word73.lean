import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S73
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw73
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2088 20 (leavesH 83066 0 36 29 249198
    (hsOf Pilot.Q73.rs) Pilot.S73.l73)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 374608) (u := 1044) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1944 20 (leavesH 83066 1044 36 27 249198
    (hsOf Pilot.Q73.rs) Pilot.S73.l73)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 374608) (u := 972) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw73
