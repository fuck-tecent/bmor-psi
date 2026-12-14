import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd57x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 57 (xC2L4i, xC2L5r, xC2L5i, xC2L67, xC3PF01, xC3PF2, xC3PG01Vr).

namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2L4i: traced 1.94 GB, model compile 2.99 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4i : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC4c true true 3 6 cs 27 (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) fun v =>
    recB2 34545120 223352319 (true && fitW 223352319 [v]) (extW 324 6 27 106616 [582743] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4i : ckTop 257897439 xC2L4i.val = true := by
  decide +kernel

-- xC2L5r: traced 1.78 GB, model compile 3.68 / replay 3.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5r : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC5c false true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4)
      (fldAt 34545120 223352319 xC2L4r.val) (fldAt 34545120 223352319 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34545120 54086616 (ok && fitW 54086616 [vh]) (extW 324 6 27 106616 [408602] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5r : ckTop 88631736 xC2L5r.val = true := by
  decide +kernel

-- xC2L5i: traced 1.87 GB, model compile 3.83 / replay 3.74 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5i : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC5c true true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4)
      (fldAt 34545120 223352319 xC2L4r.val) (fldAt 34545120 223352319 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 34545120 54086616 (ok && fitW 54086616 [vh]) (extW 324 6 27 106616 [408602] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5i : ckTop 88631736 xC2L5i.val = true := by
  decide +kernel

-- xC2L67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L67 : {v : Nat // v = cstL47 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC6 true 3 6 cs 27 (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) (fldAt 34545120 223352319 xC2L4r.val) (fldAt 34545120 223352319 xC2L4i.val) fun re6 im6 =>
    chainC7 true 3 6 cs 27 (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) (fldAt 34545120 54086616 xC2L5r.val) (fldAt 34545120 54086616 xC2L5i.val) fun re7 im7 =>
    withChk 138180480 true (extW 324 6 27 106616 [234459, 234459, 60318, 60318] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L67 : ckTop 138180480 xC2L67.val = true := by
  decide +kernel

-- xC3PF01: traced 1.51 GB, model compile 3.87 / replay 3.80 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF01 : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPF01 true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok a1 a2 =>
    recB2 0 336196332 (ok && fitW 336196332 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF01 : ckTop 672392664 xC3PF01.val = true := by
  decide +kernel

-- xC3PF2: traced 1.12 GB, model compile 3.00 / replay 2.94 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PF2 : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPF2 true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok a3 =>
    recB2 0 336196332 (ok && fitW 336196332 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PF2 : ckTop 336196332 xC3PF2.val = true := by
  decide +kernel

-- xC3PG01Vr: traced 2.15 GB, model compile 3.92 / replay 3.70 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3PG01Vr : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPG01 true 3 6 27 cs ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6) fun ok a1 a2 =>
    combVr cs (xsgOf true 3 ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩) (fldAt 0 336196332 xC3PF01.val) (fldAt 336196332 336196332 xC3PF01.val) a1 a2 fun vr2 =>
    recB2 0 336196335 (ok && fitW 336196335 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3PG01Vr : ckTop 672392670 xC3PG01Vr.val = true := by
  decide +kernel

end Pilot.Nd57
