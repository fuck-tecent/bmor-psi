import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd85x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd85x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 85 (xC4PF012, xC4PG012V, xC4L2x, xC4L3r, xC4L3i, xC4L4r, xC4L4i, xC4L5r, xC4L5i, xC4L67).

namespace Pilot.Nd85
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC4PF012: traced 1.42 GB, model compile 3.67 / replay 3.60 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PF012 : {v : Nat // v = cstL2 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyPF false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6) fun ok a1 a2 a3 =>
    recB2 0 244947456 (ok && fitW 244947456 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PF012 : ckTop 734842368 xC4PF012.val = true := by
  decide +kernel

-- xC4PG012V: traced 1.88 GB, model compile 3.48 / replay 3.29 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PG012V : {v : Nat // v = cstL2 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyPG false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 244947456 xC4PF012.val) (fldAt 244947456 244947456 xC4PF012.val) (fldAt 489894912 244947456 xC4PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 244947459 (ok && fitW 244947459 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PG012V : ckTop 489894918 xC4PG012V.val = true := by
  decide +kernel

-- xC4L2x: traced 1.07 GB, model compile 1.86 / replay 1.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L2x : {v : Nat // v = cstL2 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    withChk 50343328 true (extW 432 8 27 58263 [508745, 508745] (bias2 cs [(fldAt 0 244947459 xC4PG012V.val), (fldAt 244947459 244947459 xC4PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L2x : ckTop 50343328 xC4L2x.val = true := by
  decide +kernel

-- xC4L3r: traced 1.36 GB, model compile 3.13 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3r : {v : Nat // v = cstL3c 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyC3c false false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6)
      (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) fun ok v =>
    withChk 25171664 ok (extW 432 8 27 58263 [413588] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3r : ckTop 25171664 xC4L3r.val = true := by
  decide +kernel

-- xC4L3i: traced 1.56 GB, model compile 3.51 / replay 3.35 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3i : {v : Nat // v = cstL3c 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyC3c true false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6)
      (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) fun ok v =>
    withChk 25171664 ok (extW 432 8 27 58263 [413588] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3i : ckTop 25171664 xC4L3i.val = true := by
  decide +kernel

-- xC4L4r: traced 1.23 GB, model compile 2.07 / replay 2.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4r : {v : Nat // v = cstL45 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    chainC4c false false 0 8 cs 27 (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) fun v =>
    recB2 25171664 162731811 (true && fitW 162731811 [v]) (extW 432 8 27 58263 [318431] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4r : ckTop 187903475 xC4L4r.val = true := by
  decide +kernel

-- xC4L4i: traced 1.39 GB, model compile 2.28 / replay 2.28 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4i : {v : Nat // v = cstL45 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    chainC4c true false 0 8 cs 27 (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) fun v =>
    recB2 25171664 162731811 (true && fitW 162731811 [v]) (extW 432 8 27 58263 [318431] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4i : ckTop 187903475 xC4L4i.val = true := by
  decide +kernel

-- xC4L5r: traced 1.16 GB, model compile 2.56 / replay 2.50 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5r : {v : Nat // v = cstL45 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyC5c false false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6)
      (fldAt 25171664 162731811 xC4L4r.val) (fldAt 25171664 162731811 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 25171664 39408768 (ok && fitW 39408768 [vh]) (extW 432 8 27 58263 [223275] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5r : ckTop 64580432 xC4L5r.val = true := by
  decide +kernel

-- xC4L5i: traced 1.34 GB, model compile 2.87 / replay 2.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5i : {v : Nat // v = cstL45 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyC5c true false 0 8 27 cs ⟨false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q85.wr 5) (Pilot.Q85.wr 6)
      (fldAt 25171664 162731811 xC4L4r.val) (fldAt 25171664 162731811 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 25171664 39408768 (ok && fitW 39408768 [vh]) (extW 432 8 27 58263 [223275] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5i : ckTop 64580432 xC4L5i.val = true := by
  decide +kernel

-- xC4L67: traced 1.83 GB, model compile 2.86 / replay 2.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L67 : {v : Nat // v = cstL47 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    chainC6 false 0 8 cs 27 (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) (fldAt 25171664 162731811 xC4L4r.val) (fldAt 25171664 162731811 xC4L4i.val) fun re6 im6 =>
    chainC7 false 0 8 cs 27 (fldAt 0 244947459 xC4PG012V.val) (fldAt 244947459 244947459 xC4PG012V.val) (fldAt 25171664 39408768 xC4L5r.val) (fldAt 25171664 39408768 xC4L5i.val) fun re7 im7 =>
    withChk 100686656 true (extW 432 8 27 58263 [128117, 128117, 32961, 32961] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L67 : ckTop 100686656 xC4L67.val = true := by
  decide +kernel

end Pilot.Nd85
