import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd55x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 55 (xR3L67, xC4PF012, xC4PG012V, xC4L2x, xC4L3r, xC4L3i, xC4L4r, xC4L4i, xC4L5r, xC4L5i, xC4L67).

namespace Pilot.Nd55
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xR3L67: traced 0.85 GB, model compile 2.00 / replay 1.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L67 : {v : Nat // v = cstL67 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR67 0 5 27 cs true (fldAt 26052500 253539180 xR3L2.val) (fldAt 52105000 83338740 xR3L45.val) (fldAt 135443740 83338740 xR3L45.val) fun f6 f7 =>
    withChk 52105000 true (extW 270 5 27 96486 [212176, 54584] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L67 : ckTop 52105000 xR3L67.val = true := by
  decide +kernel

-- xC4PF012: traced 1.47 GB, model compile 3.79 / replay 3.71 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PF012 : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyPF false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6) fun ok a1 a2 a3 =>
    recB2 0 253539180 (ok && fitW 253539180 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PF012 : ckTop 760617540 xC4PF012.val = true := by
  decide +kernel

-- xC4PG012V: traced 1.95 GB, model compile 3.59 / replay 3.39 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PG012V : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyPG false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 253539180 xC4PF012.val) (fldAt 253539180 253539180 xC4PF012.val) (fldAt 507078360 253539180 xC4PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 253539183 (ok && fitW 253539183 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PG012V : ckTop 507078366 xC4PG012V.val = true := by
  decide +kernel

-- xC4L2x: traced 1.10 GB, model compile 1.90 / replay 1.90 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L2x : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    withChk 52105000 true (extW 270 5 27 96486 [842548, 842548] (bias2 cs [(fldAt 0 253539183 xC4PG012V.val), (fldAt 253539183 253539183 xC4PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L2x : ckTop 52105000 xC4L2x.val = true := by
  decide +kernel

-- xC4L3r: traced 1.41 GB, model compile 3.22 / replay 3.08 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3r : {v : Nat // v = cstL3c 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC3c false false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)
      (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) fun ok v =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3r : ckTop 26052500 xC4L3r.val = true := by
  decide +kernel

-- xC4L3i: traced 1.61 GB, model compile 3.61 / replay 3.45 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3i : {v : Nat // v = cstL3c 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC3c true false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)
      (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) fun ok v =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3i : ckTop 26052500 xC4L3i.val = true := by
  decide +kernel

-- xC4L4r: traced 1.27 GB, model compile 2.12 / replay 2.12 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4r : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC4c false false 0 5 cs 27 (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) fun v =>
    recB2 26052500 168438963 (true && fitW 168438963 [v]) (extW 270 5 27 96486 [527362] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4r : ckTop 194491463 xC4L4r.val = true := by
  decide +kernel

-- xC4L4i: traced 1.44 GB, model compile 2.34 / replay 2.34 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4i : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC4c true false 0 5 cs 27 (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) fun v =>
    recB2 26052500 168438963 (true && fitW 168438963 [v]) (extW 270 5 27 96486 [527362] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4i : ckTop 194491463 xC4L4i.val = true := by
  decide +kernel

-- xC4L5r: traced 1.20 GB, model compile 2.64 / replay 2.58 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5r : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC5c false false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)
      (fldAt 26052500 168438963 xC4L4r.val) (fldAt 26052500 168438963 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26052500 40788900 (ok && fitW 40788900 [vh]) (extW 270 5 27 96486 [369770] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5r : ckTop 66841400 xC4L5r.val = true := by
  decide +kernel

-- xC4L5i: traced 1.38 GB, model compile 2.96 / replay 2.89 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5i : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyC5c true false 0 5 27 cs ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)
      (fldAt 26052500 168438963 xC4L4r.val) (fldAt 26052500 168438963 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26052500 40788900 (ok && fitW 40788900 [vh]) (extW 270 5 27 96486 [369770] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5i : ckTop 66841400 xC4L5i.val = true := by
  decide +kernel

-- xC4L67: traced 1.90 GB, model compile 2.94 / replay 2.94 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L67 : {v : Nat // v = cstL47 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    chainC6 false 0 5 cs 27 (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) (fldAt 26052500 168438963 xC4L4r.val) (fldAt 26052500 168438963 xC4L4i.val) fun re6 im6 =>
    chainC7 false 0 5 cs 27 (fldAt 0 253539183 xC4PG012V.val) (fldAt 253539183 253539183 xC4PG012V.val) (fldAt 26052500 40788900 xC4L5r.val) (fldAt 26052500 40788900 xC4L5i.val) fun re7 im7 =>
    withChk 104210000 true (extW 270 5 27 96486 [212176, 212176, 54584, 54584] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L67 : ckTop 104210000 xC4L67.val = true := by
  decide +kernel

end Pilot.Nd55
