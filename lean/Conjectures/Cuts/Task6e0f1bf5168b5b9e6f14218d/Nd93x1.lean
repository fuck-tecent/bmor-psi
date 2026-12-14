import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd93x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd93x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 93 (xC2PF01, xC2PF2, xC2PG01Vr, xC2PG2Vi).

namespace Pilot.Nd93
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2PF01: traced 1.41 GB, model compile 3.64 / replay 3.57 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF01 : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPF01 true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4) fun ok a1 a2 =>
    recB2 0 334018620 (ok && fitW 334018620 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF01 : ckTop 668037240 xC2PF01.val = true := by
  decide +kernel

-- xC2PF2: traced 1.02 GB, model compile 2.77 / replay 2.72 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF2 : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPF2 true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4) fun ok a3 =>
    recB2 0 334018620 (ok && fitW 334018620 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF2 : ckTop 334018620 xC2PF2.val = true := by
  decide +kernel

-- xC2PG01Vr: traced 1.95 GB, model compile 3.59 / replay 3.40 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG01Vr : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPG01 true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4) fun ok a1 a2 =>
    combVr cs (xsgOf true 0 ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 334018620 xC2PF01.val) (fldAt 334018620 334018620 xC2PF01.val) a1 a2 fun vr2 =>
    recB2 0 334018623 (ok && fitW 334018623 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG01Vr : ckTop 668037246 xC2PG01Vr.val = true := by
  decide +kernel

-- xC2PG2Vi: traced 1.73 GB, model compile 3.24 / replay 3.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG2Vi : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPG2 true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4) fun ok a3 =>
    combViE cs (xsgOf true 0 ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 334018620 xC2PF01.val) (fldAt 0 334018620 xC2PF2.val) (fldAt 334018623 334018623 xC2PG01Vr.val) a3 fun vi2 =>
    recB2 0 334018623 (ok && fitW 334018623 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG2Vi : ckTop 334018623 xC2PG2Vi.val = true := by
  decide +kernel

end Pilot.Nd93
