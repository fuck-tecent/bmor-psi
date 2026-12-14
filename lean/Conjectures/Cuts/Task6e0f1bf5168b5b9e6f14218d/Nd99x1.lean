import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd99x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 99 (xC2PF01, xC2PF2, xC2PG01Vr, xC2PG2Vi).

namespace Pilot.Nd99
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2PF01: traced 1.42 GB, model compile 3.67 / replay 3.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF01 : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPF01 true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4) fun ok a1 a2 =>
    recB2 0 337044240 (ok && fitW 337044240 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF01 : ckTop 674088480 xC2PF01.val = true := by
  decide +kernel

-- xC2PF2: traced 1.03 GB, model compile 2.79 / replay 2.74 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF2 : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPF2 true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4) fun ok a3 =>
    recB2 0 337044240 (ok && fitW 337044240 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF2 : ckTop 337044240 xC2PF2.val = true := by
  decide +kernel

-- xC2PG01Vr: traced 1.97 GB, model compile 3.62 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG01Vr : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPG01 true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4) fun ok a1 a2 =>
    combVr cs (xsgOf true 0 ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 337044240 xC2PF01.val) (fldAt 337044240 337044240 xC2PF01.val) a1 a2 fun vr2 =>
    recB2 0 337044243 (ok && fitW 337044243 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG01Vr : ckTop 674088486 xC2PG01Vr.val = true := by
  decide +kernel

-- xC2PG2Vi: traced 1.75 GB, model compile 3.26 / replay 3.09 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG2Vi : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPG2 true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4) fun ok a3 =>
    combViE cs (xsgOf true 0 ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 337044240 xC2PF01.val) (fldAt 0 337044240 xC2PF2.val) (fldAt 337044243 337044243 xC2PG01Vr.val) a3 fun vi2 =>
    recB2 0 337044243 (ok && fitW 337044243 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG2Vi : ckTop 337044243 xC2PG2Vi.val = true := by
  decide +kernel

end Pilot.Nd99
