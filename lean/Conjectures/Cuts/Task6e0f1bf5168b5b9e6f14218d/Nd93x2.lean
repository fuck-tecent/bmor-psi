import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd93x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd93x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 93 (xC2L2x, xC2L3r, xC2L3i, xC2L4r, xC2L4i, xC2L5r, xC2L5i, xC2L6, xC2L7, xC3PF01, xC3PF2).

namespace Pilot.Nd93
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2L2x: traced 1.45 GB, model compile 2.36 / replay 2.36 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L2x : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    withChk 68647760 true (extW 540 10 27 63558 [554995, 554995] (bias2 cs [(fldAt 0 334018623 xC2PG01Vr.val), (fldAt 0 334018623 xC2PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L2x : ckTop 68647760 xC2L2x.val = true := by
  decide +kernel

-- xC2L3r: traced 1.76 GB, model compile 3.91 / replay 3.73 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3r : {v : Nat // v = cstL3c 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC3c false true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)
      (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) fun ok v =>
    withChk 34323880 ok (extW 540 10 27 63558 [451187] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3r : ckTop 34323880 xC2L3r.val = true := by
  decide +kernel

-- xC2L3i: traced 1.89 GB, model compile 4.15 / replay 3.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3i : {v : Nat // v = cstL3c 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC3c true true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)
      (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) fun ok v =>
    withChk 34323880 ok (extW 540 10 27 63558 [451187] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3i : ckTop 34323880 xC2L3i.val = true := by
  decide +kernel

-- xC2L4r: traced 1.70 GB, model compile 2.68 / replay 2.68 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4r : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC4c false true 0 10 cs 27 (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) fun v =>
    recB2 34323880 221905983 (true && fitW 221905983 [v]) (extW 540 10 27 63558 [347379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4r : ckTop 256229863 xC2L4r.val = true := by
  decide +kernel

-- xC2L4i: traced 1.75 GB, model compile 2.75 / replay 2.75 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4i : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC4c true true 0 10 cs 27 (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) fun v =>
    recB2 34323880 221905983 (true && fitW 221905983 [v]) (extW 540 10 27 63558 [347379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4i : ckTop 256229863 xC2L4i.val = true := by
  decide +kernel

-- xC2L5r: traced 1.58 GB, model compile 3.32 / replay 3.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5r : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC5c false true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)
      (fldAt 34323880 221905983 xC2L4r.val) (fldAt 34323880 221905983 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34323880 53737560 (ok && fitW 53737560 [vh]) (extW 540 10 27 63558 [243572] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5r : ckTop 88061440 xC2L5r.val = true := by
  decide +kernel

-- xC2L5i: traced 1.67 GB, model compile 3.47 / replay 3.39 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5i : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyC5c true true 0 10 27 cs ⟨true, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 3) (Pilot.Q93.wr 4)
      (fldAt 34323880 221905983 xC2L4r.val) (fldAt 34323880 221905983 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34323880 53737560 (ok && fitW 53737560 [vh]) (extW 540 10 27 63558 [243572] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5i : ckTop 88061440 xC2L5i.val = true := by
  decide +kernel

-- xC2L6: traced 1.85 GB, model compile 2.87 / replay 2.87 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L6 : {v : Nat // v = cstL47 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC6 true 0 10 cs 27 (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) (fldAt 34323880 221905983 xC2L4r.val) (fldAt 34323880 221905983 xC2L4i.val) fun re6 im6 =>
    withChk 68647760 true (extW 540 10 27 63558 [139763, 139763] [re6, im6])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L6 : ckTop 68647760 xC2L6.val = true := by
  decide +kernel

-- xC2L7: traced 1.19 GB, model compile 2.02 / replay 2.02 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L7 : {v : Nat // v = cstL67 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    chainC7 true 0 10 cs 27 (fldAt 0 334018623 xC2PG01Vr.val) (fldAt 0 334018623 xC2PG2Vi.val) (fldAt 34323880 53737560 xC2L5r.val) (fldAt 34323880 53737560 xC2L5i.val) fun re7 im7 =>
    withChk 68647760 true (extW 540 10 27 63558 [35956, 35956] [re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L7 : ckTop 68647760 xC2L7.val = true := by
  decide +kernel

-- xC3PF01: traced 1.41 GB, model compile 3.64 / replay 3.57 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF01 : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPF01 true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6) fun ok a1 a2 =>
    recB2 0 334018620 (ok && fitW 334018620 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF01 : ckTop 668037240 xC3PF01.val = true := by
  decide +kernel

-- xC3PF2: traced 1.02 GB, model compile 2.77 / replay 2.72 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF2 : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyPF2 true 0 10 27 cs ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q93.wr 5) (Pilot.Q93.wr 6) fun ok a3 =>
    recB2 0 334018620 (ok && fitW 334018620 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF2 : ckTop 334018620 xC3PF2.val = true := by
  decide +kernel

end Pilot.Nd93
