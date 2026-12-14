import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd81x3 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 81 (xC3PF01, xC3PF2, xC3PG01Vr, xC3PG2Vi).

namespace Pilot.Nd81
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC3PF01: traced 1.64 GB, model compile 4.15 / replay 4.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF01 : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyPF01 true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok a1 a2 =>
    recB2 0 363789468 (ok && fitW 363789468 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF01 : ckTop 727578936 xC3PF01.val = true := by
  decide +kernel

-- xC3PF2: traced 1.22 GB, model compile 3.20 / replay 3.14 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF2 : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyPF2 true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok a3 =>
    recB2 0 363789468 (ok && fitW 363789468 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF2 : ckTop 363789468 xC3PF2.val = true := by
  decide +kernel

-- xC3PG01Vr: traced 2.33 GB, model compile 4.20 / replay 3.97 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG01Vr : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyPG01 true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok a1 a2 =>
    combVr cs (xsgOf true 2 ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩) (fldAt 0 363789468 xC3PF01.val) (fldAt 363789468 363789468 xC3PF01.val) a1 a2 fun vr2 =>
    recB2 0 363789471 (ok && fitW 363789471 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG01Vr : ckTop 727578942 xC3PG01Vr.val = true := by
  decide +kernel

-- xC3PG2Vi: traced 2.09 GB, model compile 3.82 / replay 3.61 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG2Vi : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyPG2 true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok a3 =>
    combViE cs (xsgOf true 2 ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩) (fldAt 0 363789468 xC3PF01.val) (fldAt 0 363789468 xC3PF2.val) (fldAt 363789471 363789471 xC3PG01Vr.val) a3 fun vi2 =>
    recB2 0 363789471 (ok && fitW 363789471 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG2Vi : ckTop 363789471 xC3PG2Vi.val = true := by
  decide +kernel

end Pilot.Nd81
