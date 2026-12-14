import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd99x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 99 (xC2L2x, xC2L3r, xC2L3i, xC2L4r, xC2L4i, xC2L5r, xC2L5i, xC2L6, xC2L7, xC3PF01, xC3PF2).

namespace Pilot.Nd99
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2L2x: traced 1.47 GB, model compile 2.38 / replay 2.38 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L2x : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    withChk 69269840 true (extW 540 10 27 64134 [560022, 560022] (bias2 cs [(fldAt 0 337044243 xC2PG01Vr.val), (fldAt 0 337044243 xC2PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L2x : ckTop 69269840 xC2L2x.val = true := by
  decide +kernel

-- xC2L3r: traced 1.78 GB, model compile 3.94 / replay 3.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3r : {v : Nat // v = cstL3c 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC3c false true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4)
      (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) fun ok v =>
    withChk 34634920 ok (extW 540 10 27 64134 [455274] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3r : ckTop 34634920 xC2L3r.val = true := by
  decide +kernel

-- xC2L3i: traced 1.90 GB, model compile 4.18 / replay 3.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3i : {v : Nat // v = cstL3c 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC3c true true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4)
      (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) fun ok v =>
    withChk 34634920 ok (extW 540 10 27 64134 [455274] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3i : ckTop 34634920 xC2L3i.val = true := by
  decide +kernel

-- xC2L4r: traced 1.72 GB, model compile 2.71 / replay 2.71 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4r : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC4c false true 0 10 cs 27 (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) fun v =>
    recB2 34634920 223916403 (true && fitW 223916403 [v]) (extW 540 10 27 64134 [350526] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4r : ckTop 258551323 xC2L4r.val = true := by
  decide +kernel

-- xC2L4i: traced 1.78 GB, model compile 2.78 / replay 2.78 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4i : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC4c true true 0 10 cs 27 (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) fun v =>
    recB2 34634920 223916403 (true && fitW 223916403 [v]) (extW 540 10 27 64134 [350526] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4i : ckTop 258551323 xC2L4i.val = true := by
  decide +kernel

-- xC2L5r: traced 1.60 GB, model compile 3.35 / replay 3.27 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5r : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC5c false true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4)
      (fldAt 34634920 223916403 xC2L4r.val) (fldAt 34634920 223916403 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34634920 54225180 (ok && fitW 54225180 [vh]) (extW 540 10 27 64134 [245779] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5r : ckTop 88860100 xC2L5r.val = true := by
  decide +kernel

-- xC2L5i: traced 1.68 GB, model compile 3.50 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5i : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC5c true true 0 10 27 cs ⟨true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 3) (Pilot.Q99.wr 4)
      (fldAt 34634920 223916403 xC2L4r.val) (fldAt 34634920 223916403 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34634920 54225180 (ok && fitW 54225180 [vh]) (extW 540 10 27 64134 [245779] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5i : ckTop 88860100 xC2L5i.val = true := by
  decide +kernel

-- xC2L6: traced 1.86 GB, model compile 2.89 / replay 2.89 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L6 : {v : Nat // v = cstL47 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC6 true 0 10 cs 27 (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) (fldAt 34634920 223916403 xC2L4r.val) (fldAt 34634920 223916403 xC2L4i.val) fun re6 im6 =>
    withChk 69269840 true (extW 540 10 27 64134 [141030, 141030] [re6, im6])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L6 : ckTop 69269840 xC2L6.val = true := by
  decide +kernel

-- xC2L7: traced 1.20 GB, model compile 2.03 / replay 2.03 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L7 : {v : Nat // v = cstL67 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC7 true 0 10 cs 27 (fldAt 0 337044243 xC2PG01Vr.val) (fldAt 0 337044243 xC2PG2Vi.val) (fldAt 34634920 54225180 xC2L5r.val) (fldAt 34634920 54225180 xC2L5i.val) fun re7 im7 =>
    withChk 69269840 true (extW 540 10 27 64134 [36283, 36283] [re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L7 : ckTop 69269840 xC2L7.val = true := by
  decide +kernel

-- xC3PF01: traced 1.42 GB, model compile 3.67 / replay 3.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF01 : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPF01 true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6) fun ok a1 a2 =>
    recB2 0 337044240 (ok && fitW 337044240 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF01 : ckTop 674088480 xC3PF01.val = true := by
  decide +kernel

-- xC3PF2: traced 1.03 GB, model compile 2.79 / replay 2.74 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF2 : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPF2 true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6) fun ok a3 =>
    recB2 0 337044240 (ok && fitW 337044240 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF2 : ckTop 337044240 xC3PF2.val = true := by
  decide +kernel

end Pilot.Nd99
