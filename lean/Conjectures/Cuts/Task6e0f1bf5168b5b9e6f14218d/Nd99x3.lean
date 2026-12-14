import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd99x3 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 99 (xC3PG01Vr, xC3PG2Vi, xC3L2x, xC3L3r, xC3L3i, xC3L4r, xC3L4i, xC3L5r, xC3L5i, xC3L6, xC3L7).

namespace Pilot.Nd99
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC3PG01Vr: traced 1.97 GB, model compile 3.62 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG01Vr : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPG01 true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6) fun ok a1 a2 =>
    combVr cs (xsgOf true 0 ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 337044240 xC3PF01.val) (fldAt 337044240 337044240 xC3PF01.val) a1 a2 fun vr2 =>
    recB2 0 337044243 (ok && fitW 337044243 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG01Vr : ckTop 674088486 xC3PG01Vr.val = true := by
  decide +kernel

-- xC3PG2Vi: traced 1.75 GB, model compile 3.26 / replay 3.09 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG2Vi : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyPG2 true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6) fun ok a3 =>
    combViE cs (xsgOf true 0 ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩) (fldAt 0 337044240 xC3PF01.val) (fldAt 0 337044240 xC3PF2.val) (fldAt 337044243 337044243 xC3PG01Vr.val) a3 fun vi2 =>
    recB2 0 337044243 (ok && fitW 337044243 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG2Vi : ckTop 337044243 xC3PG2Vi.val = true := by
  decide +kernel

-- xC3L2x: traced 1.47 GB, model compile 2.38 / replay 2.38 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L2x : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    withChk 69269840 true (extW 540 10 27 64134 [560022, 560022] (bias2 cs [(fldAt 0 337044243 xC3PG01Vr.val), (fldAt 0 337044243 xC3PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L2x : ckTop 69269840 xC3L2x.val = true := by
  decide +kernel

-- xC3L3r: traced 1.78 GB, model compile 3.94 / replay 3.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3r : {v : Nat // v = cstL3c 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC3c false true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6)
      (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) fun ok v =>
    withChk 34634920 ok (extW 540 10 27 64134 [455274] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3r : ckTop 34634920 xC3L3r.val = true := by
  decide +kernel

-- xC3L3i: traced 1.90 GB, model compile 4.18 / replay 3.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3i : {v : Nat // v = cstL3c 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC3c true true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6)
      (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) fun ok v =>
    withChk 34634920 ok (extW 540 10 27 64134 [455274] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3i : ckTop 34634920 xC3L3i.val = true := by
  decide +kernel

-- xC3L4r: traced 1.72 GB, model compile 2.71 / replay 2.71 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4r : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC4c false true 0 10 cs 27 (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) fun v =>
    recB2 34634920 223916403 (true && fitW 223916403 [v]) (extW 540 10 27 64134 [350526] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4r : ckTop 258551323 xC3L4r.val = true := by
  decide +kernel

-- xC3L4i: traced 1.78 GB, model compile 2.78 / replay 2.78 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4i : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC4c true true 0 10 cs 27 (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) fun v =>
    recB2 34634920 223916403 (true && fitW 223916403 [v]) (extW 540 10 27 64134 [350526] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4i : ckTop 258551323 xC3L4i.val = true := by
  decide +kernel

-- xC3L5r: traced 1.60 GB, model compile 3.35 / replay 3.27 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5r : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC5c false true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6)
      (fldAt 34634920 223916403 xC3L4r.val) (fldAt 34634920 223916403 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34634920 54225180 (ok && fitW 54225180 [vh]) (extW 540 10 27 64134 [245779] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5r : ckTop 88860100 xC3L5r.val = true := by
  decide +kernel

-- xC3L5i: traced 1.68 GB, model compile 3.50 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5i : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyC5c true true 0 10 27 cs ⟨true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q99.wr 5) (Pilot.Q99.wr 6)
      (fldAt 34634920 223916403 xC3L4r.val) (fldAt 34634920 223916403 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34634920 54225180 (ok && fitW 54225180 [vh]) (extW 540 10 27 64134 [245779] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5i : ckTop 88860100 xC3L5i.val = true := by
  decide +kernel

-- xC3L6: traced 1.86 GB, model compile 2.89 / replay 2.89 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L6 : {v : Nat // v = cstL47 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC6 true 0 10 cs 27 (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) (fldAt 34634920 223916403 xC3L4r.val) (fldAt 34634920 223916403 xC3L4i.val) fun re6 im6 =>
    withChk 69269840 true (extW 540 10 27 64134 [141030, 141030] [re6, im6])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L6 : ckTop 69269840 xC3L6.val = true := by
  decide +kernel

-- xC3L7: traced 1.20 GB, model compile 2.03 / replay 2.03 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L7 : {v : Nat // v = cstL67 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    chainC7 true 0 10 cs 27 (fldAt 0 337044243 xC3PG01Vr.val) (fldAt 0 337044243 xC3PG2Vi.val) (fldAt 34634920 54225180 xC3L5r.val) (fldAt 34634920 54225180 xC3L5i.val) fun re7 im7 =>
    withChk 69269840 true (extW 540 10 27 64134 [36283, 36283] [re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L7 : ckTop 69269840 xC3L7.val = true := by
  decide +kernel

end Pilot.Nd99
