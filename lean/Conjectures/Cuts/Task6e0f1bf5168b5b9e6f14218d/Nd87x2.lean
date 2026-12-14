import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd87x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd87x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 87 (xC5PF012, xC5PG012V, xC5L2x, xC5L3r, xC5L3i, xC5L4r, xC5L4i, xC5L5r, xC5L5i, xC5L67).

namespace Pilot.Nd87
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC5PF012: traced 1.43 GB, model compile 3.68 / replay 3.61 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PF012 : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyPF false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8) fun ok a1 a2 a3 =>
    recB2 0 245673540 (ok && fitW 245673540 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5PF012 : ckTop 737020620 xC5PF012.val = true := by
  decide +kernel

-- xC5PG012V: traced 1.89 GB, model compile 3.49 / replay 3.30 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5PG012V : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyPG false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 245673540 xC5PF012.val) (fldAt 245673540 245673540 xC5PF012.val) (fldAt 491347080 245673540 xC5PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 245673543 (ok && fitW 245673543 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5PG012V : ckTop 491347086 xC5PG012V.val = true := by
  decide +kernel

-- xC5L2x: traced 1.07 GB, model compile 1.86 / replay 1.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L2x : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    withChk 50490776 true (extW 378 7 27 66782 [583148, 583148] (bias2 cs [(fldAt 0 245673543 xC5PG012V.val), (fldAt 245673543 245673543 xC5PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L2x : ckTop 50490776 xC5L2x.val = true := by
  decide +kernel

-- xC5L3r: traced 1.37 GB, model compile 3.14 / replay 3.00 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3r : {v : Nat // v = cstL3c 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyC3c false false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)
      (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) fun ok v =>
    withChk 25245388 ok (extW 378 7 27 66782 [474075] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L3r : ckTop 25245388 xC5L3r.val = true := by
  decide +kernel

-- xC5L3i: traced 1.56 GB, model compile 3.52 / replay 3.36 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3i : {v : Nat // v = cstL3c 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyC3c true false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)
      (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) fun ok v =>
    withChk 25245388 ok (extW 378 7 27 66782 [474075] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L3i : ckTop 25245388 xC5L3i.val = true := by
  decide +kernel

-- xC5L4r: traced 1.23 GB, model compile 2.07 / replay 2.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4r : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    chainC4c false false 0 7 cs 27 (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) fun v =>
    recB2 25245388 163214355 (true && fitW 163214355 [v]) (extW 378 7 27 66782 [365002] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L4r : ckTop 188459743 xC5L4r.val = true := by
  decide +kernel

-- xC5L4i: traced 1.40 GB, model compile 2.28 / replay 2.28 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4i : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    chainC4c true false 0 7 cs 27 (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) fun v =>
    recB2 25245388 163214355 (true && fitW 163214355 [v]) (extW 378 7 27 66782 [365002] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L4i : ckTop 188459743 xC5L4i.val = true := by
  decide +kernel

-- xC5L5r: traced 1.17 GB, model compile 2.57 / replay 2.51 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5r : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyC5c false false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)
      (fldAt 25245388 163214355 xC5L4r.val) (fldAt 25245388 163214355 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 25245388 39525948 (ok && fitW 39525948 [vh]) (extW 378 7 27 66782 [255930] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L5r : ckTop 64771336 xC5L5r.val = true := by
  decide +kernel

-- xC5L5i: traced 1.34 GB, model compile 2.88 / replay 2.82 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5i : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyC5c true false 0 7 27 cs ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)
      (fldAt 25245388 163214355 xC5L4r.val) (fldAt 25245388 163214355 xC5L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 25245388 39525948 (ok && fitW 39525948 [vh]) (extW 378 7 27 66782 [255930] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L5i : ckTop 64771336 xC5L5i.val = true := by
  decide +kernel

-- xC5L67: traced 1.84 GB, model compile 2.86 / replay 2.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L67 : {v : Nat // v = cstL47 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    chainC6 false 0 7 cs 27 (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) (fldAt 25245388 163214355 xC5L4r.val) (fldAt 25245388 163214355 xC5L4i.val) fun re6 im6 =>
    chainC7 false 0 7 cs 27 (fldAt 0 245673543 xC5PG012V.val) (fldAt 245673543 245673543 xC5PG012V.val) (fldAt 25245388 39525948 xC5L5r.val) (fldAt 25245388 39525948 xC5L5i.val) fun re7 im7 =>
    withChk 100981552 true (extW 378 7 27 66782 [146856, 146856, 37784, 37784] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L67 : ckTop 100981552 xC5L67.val = true := by
  decide +kernel

end Pilot.Nd87
