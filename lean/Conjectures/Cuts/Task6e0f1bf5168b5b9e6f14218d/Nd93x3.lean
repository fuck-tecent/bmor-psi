import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd93x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd93x3 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 93 (xC3PG01Vr, xC3PG2Vi, xC3L2x, xC3L3r, xC3L3i, xC3L4r, xC3L4i, xC3L5r, xC3L5i, xC3L6, xC3L7).

namespace Pilot.Nd93
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC3PG01Vr: traced 1.95 GB, model compile 3.59 / replay 3.40 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG01Vr : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPG01 true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6) fun ok a1 a2 =>
    combVr cs (xsgOf true 0 ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 334018620 xC3PF01.val) (fldAt 334018620 334018620 xC3PF01.val) a1 a2 fun vr2 =>
    recB2 0 334018623 (ok && fitW 334018623 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG01Vr : ckTop 668037246 xC3PG01Vr.val = true := by
  decide +kernel

-- xC3PG2Vi: traced 1.73 GB, model compile 3.24 / replay 3.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG2Vi : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPG2 true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6) fun ok a3 =>
    combViE cs (xsgOf true 0 ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 334018620 xC3PF01.val) (fldAt 0 334018620 xC3PF2.val) (fldAt 334018623 334018623 xC3PG01Vr.val) a3 fun vi2 =>
    recB2 0 334018623 (ok && fitW 334018623 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG2Vi : ckTop 334018623 xC3PG2Vi.val = true := by
  decide +kernel

-- xC3L2x: traced 1.45 GB, model compile 2.36 / replay 2.36 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L2x : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    withChk 68647760 true (extW 540 10 27 63558 [554995, 554995] (bias2 cs [(fldAt 0 334018623 xC3PG01Vr.val), (fldAt 0 334018623 xC3PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L2x : ckTop 68647760 xC3L2x.val = true := by
  decide +kernel

-- xC3L3r: traced 1.76 GB, model compile 3.91 / replay 3.73 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3r : {v : Nat // v = cstL3c 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC3c false true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)
      (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) fun ok v =>
    withChk 34323880 ok (extW 540 10 27 63558 [451187] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3r : ckTop 34323880 xC3L3r.val = true := by
  decide +kernel

-- xC3L3i: traced 1.89 GB, model compile 4.15 / replay 3.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3i : {v : Nat // v = cstL3c 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC3c true true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)
      (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) fun ok v =>
    withChk 34323880 ok (extW 540 10 27 63558 [451187] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3i : ckTop 34323880 xC3L3i.val = true := by
  decide +kernel

-- xC3L4r: traced 1.70 GB, model compile 2.68 / replay 2.68 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4r : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC4c false true 0 10 cs 27 (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) fun v =>
    recB2 34323880 221905983 (true && fitW 221905983 [v]) (extW 540 10 27 63558 [347379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4r : ckTop 256229863 xC3L4r.val = true := by
  decide +kernel

-- xC3L4i: traced 1.75 GB, model compile 2.75 / replay 2.75 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4i : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC4c true true 0 10 cs 27 (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) fun v =>
    recB2 34323880 221905983 (true && fitW 221905983 [v]) (extW 540 10 27 63558 [347379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4i : ckTop 256229863 xC3L4i.val = true := by
  decide +kernel

-- xC3L5r: traced 1.58 GB, model compile 3.32 / replay 3.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5r : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC5c false true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)
      (fldAt 34323880 221905983 xC3L4r.val) (fldAt 34323880 221905983 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34323880 53737560 (ok && fitW 53737560 [vh]) (extW 540 10 27 63558 [243572] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5r : ckTop 88061440 xC3L5r.val = true := by
  decide +kernel

-- xC3L5i: traced 1.67 GB, model compile 3.47 / replay 3.39 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5i : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC5c true true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6)
      (fldAt 34323880 221905983 xC3L4r.val) (fldAt 34323880 221905983 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34323880 53737560 (ok && fitW 53737560 [vh]) (extW 540 10 27 63558 [243572] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5i : ckTop 88061440 xC3L5i.val = true := by
  decide +kernel

-- xC3L6: traced 1.85 GB, model compile 2.87 / replay 2.87 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L6 : {v : Nat // v = cstL47 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC6 true 0 10 cs 27 (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) (fldAt 34323880 221905983 xC3L4r.val) (fldAt 34323880 221905983 xC3L4i.val) fun re6 im6 =>
    withChk 68647760 true (extW 540 10 27 63558 [139763, 139763] [re6, im6])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L6 : ckTop 68647760 xC3L6.val = true := by
  decide +kernel

-- xC3L7: traced 1.19 GB, model compile 2.02 / replay 2.02 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L7 : {v : Nat // v = cstL67 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC7 true 0 10 cs 27 (fldAt 0 334018623 xC3PG01Vr.val) (fldAt 0 334018623 xC3PG2Vi.val) (fldAt 34323880 53737560 xC3L5r.val) (fldAt 34323880 53737560 xC3L5i.val) fun re7 im7 =>
    withChk 68647760 true (extW 540 10 27 63558 [35956, 35956] [re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L7 : ckTop 68647760 xC3L7.val = true := by
  decide +kernel

end Pilot.Nd93
