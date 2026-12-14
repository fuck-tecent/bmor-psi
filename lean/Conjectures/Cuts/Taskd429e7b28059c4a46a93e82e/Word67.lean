import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S67
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Half

/-! Pack the two cyclic channels, with a checked decoding for each. -/
namespace Pilot.Fw67
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f0 : {v : Nat // v = catS 1914 20 (leavesH 90607 0 33 29 271821
    (hsOf Pilot.Q67.rs) Pilot.S67.l67)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 408617) (u := 957) ?z⟩
  case z => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def f1 : {v : Nat // v = catS 1782 20 (leavesH 90607 957 33 27 271821
    (hsOf Pilot.Q67.rs) Pilot.S67.l67)} := by
  refine ⟨_, PrimeAP.Half.sound (v := ?c) (m := 408617) (u := 891) ?z⟩
  case z => conv => rhs; whnf

end Pilot.Fw67
