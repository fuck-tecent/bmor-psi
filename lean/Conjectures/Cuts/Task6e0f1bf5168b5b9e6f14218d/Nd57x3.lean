import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd57x3 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 57 (xC3PG2Vi, xC3L2x, xC3L3m, xC3L3mx, xC3L3rs, xC3L3is, xC3L4r, xC3L4i, xC3L5r, xC3L5i, xC3L67).

namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC3PG2Vi: traced 1.93 GB, model compile 3.56 / replay 3.37 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG2Vi : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPG2 true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok a3 =>
    combViE cs (xsgOf true 3 ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩) (fldAt 0 336196332 xC3PF01.val) (fldAt 0 336196332 xC3PF2.val) (fldAt 336196335 336196335 xC3PG01Vr.val) a3 fun vi2 =>
    recB2 0 336196335 (ok && fitW 336196335 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG2Vi : ckTop 336196335 xC3PG2Vi.val = true := by
  decide +kernel

-- xC3L2x: traced 1.46 GB, model compile 2.37 / replay 2.37 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L2x : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    withChk 69090240 true (extW 324 6 27 106616 [931027, 931027] (bias2 cs [(fldAt 0 336196335 xC3PG01Vr.val), (fldAt 0 336196335 xC3PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L2x : ckTop 69090240 xC3L2x.val = true := by
  decide +kernel

-- xC3L3m: traced 0.82 GB, model compile 2.31 / replay 2.27 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3m : {v : Nat // v = bodyC3m true 3 6 27 ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok Mr Mi _ =>
    recB2 0 254452428 (ok && fitW 254452428 [Mr, Mi]) 0 [Mr, Mi]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3m : ckTop 508904856 xC3L3m.val = true := by
  decide +kernel

-- xC3L3mx: traced 0.56 GB, model compile 1.74 / replay 1.71 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3mx : {v : Nat // v = bodyC3m true 3 6 27 ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok _ _ Mx =>
    recB2 0 254452428 (ok && fitW 254452428 [Mx]) 0 [Mx]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3mx : ckTop 254452428 xC3L3mx.val = true := by
  decide +kernel

-- xC3L3rs: traced 1.72 GB, model compile 2.70 / replay 2.70 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3rs : {v : Nat // v = cstL3c 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC3s false true 3 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩ (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) (fldAt 0 254452428 xC3L3m.val) (fldAt 254452428 254452428 xC3L3m.val) (fldAt 0 254452428 xC3L3mx.val) fun v =>
    withChk 34545120 true (extW 324 6 27 106616 [756885] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3rs : ckTop 34545120 xC3L3rs.val = true := by
  decide +kernel

-- xC3L3is: traced 1.84 GB, model compile 2.87 / replay 2.87 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3is : {v : Nat // v = cstL3c 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC3s true true 3 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩ (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) (fldAt 0 254452428 xC3L3m.val) (fldAt 254452428 254452428 xC3L3m.val) (fldAt 0 254452428 xC3L3mx.val) fun v =>
    withChk 34545120 true (extW 324 6 27 106616 [756885] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3is : ckTop 34545120 xC3L3is.val = true := by
  decide +kernel

-- xC3L4r: traced 1.88 GB, model compile 2.92 / replay 2.92 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4r : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC4c false true 3 6 cs 27 (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) fun v =>
    recB2 34545120 223352319 (true && fitW 223352319 [v]) (extW 324 6 27 106616 [582743] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4r : ckTop 257897439 xC3L4r.val = true := by
  decide +kernel

-- xC3L4i: traced 1.94 GB, model compile 2.99 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4i : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC4c true true 3 6 cs 27 (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) fun v =>
    recB2 34545120 223352319 (true && fitW 223352319 [v]) (extW 324 6 27 106616 [582743] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4i : ckTop 257897439 xC3L4i.val = true := by
  decide +kernel

-- xC3L5r: traced 1.78 GB, model compile 3.68 / replay 3.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5r : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC5c false true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6)
      (fldAt 34545120 223352319 xC3L4r.val) (fldAt 34545120 223352319 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34545120 54086616 (ok && fitW 54086616 [vh]) (extW 324 6 27 106616 [408602] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5r : ckTop 88631736 xC3L5r.val = true := by
  decide +kernel

-- xC3L5i: traced 1.87 GB, model compile 3.83 / replay 3.74 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5i : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC5c true true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6)
      (fldAt 34545120 223352319 xC3L4r.val) (fldAt 34545120 223352319 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34545120 54086616 (ok && fitW 54086616 [vh]) (extW 324 6 27 106616 [408602] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5i : ckTop 88631736 xC3L5i.val = true := by
  decide +kernel

-- xC3L67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L67 : {v : Nat // v = cstL47 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC6 true 3 6 cs 27 (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) (fldAt 34545120 223352319 xC3L4r.val) (fldAt 34545120 223352319 xC3L4i.val) fun re6 im6 =>
    chainC7 true 3 6 cs 27 (fldAt 0 336196335 xC3PG01Vr.val) (fldAt 0 336196335 xC3PG2Vi.val) (fldAt 34545120 54086616 xC3L5r.val) (fldAt 34545120 54086616 xC3L5i.val) fun re7 im7 =>
    withChk 138180480 true (extW 324 6 27 106616 [234459, 234459, 60318, 60318] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L67 : ckTop 138180480 xC3L67.val = true := by
  decide +kernel

end Pilot.Nd57
