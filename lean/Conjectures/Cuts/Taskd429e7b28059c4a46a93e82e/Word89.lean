import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S89
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw89
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 2640 20 (leavesH 67968 0 44 30 203905
    (hsOf Pilot.Q89.rs) Pilot.S89.l89)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 306523) (u := 1320) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 2376 20 (leavesH 67968 1320 44 27 203905
    (hsOf Pilot.Q89.rs) Pilot.S89.l89)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 306523) (u := 1188) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw89
