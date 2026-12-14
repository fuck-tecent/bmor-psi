import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd57x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 57 (xC2PF2, xC2PG01Vr, xC2PG2Vi, xC2L2x, xC2L3m, xC2L3mx, xC2L3rs, xC2L3is, xC2L4r).

namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2PF2: traced 1.12 GB, model compile 3.00 / replay 2.94 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF2 : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPF2 true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok a3 =>
    recB2 0 336196332 (ok && fitW 336196332 [a3]) 0 [a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF2 : ckTop 336196332 xC2PF2.val = true := by
  decide +kernel

-- xC2PG01Vr: traced 2.15 GB, model compile 3.92 / replay 3.70 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG01Vr : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPG01 true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok a1 a2 =>
    combVr cs (xsgOf true 3 ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩) (fldAt 0 336196332 xC2PF01.val) (fldAt 336196332 336196332 xC2PF01.val) a1 a2 fun vr2 =>
    recB2 0 336196335 (ok && fitW 336196335 [vr2, a1]) 0 [vr2, a1]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG01Vr : ckTop 672392670 xC2PG01Vr.val = true := by
  decide +kernel

-- xC2PG2Vi: traced 1.93 GB, model compile 3.56 / replay 3.37 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PG2Vi : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPG2 true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok a3 =>
    combViE cs (xsgOf true 3 ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩) (fldAt 0 336196332 xC2PF01.val) (fldAt 0 336196332 xC2PF2.val) (fldAt 336196335 336196335 xC2PG01Vr.val) a3 fun vi2 =>
    recB2 0 336196335 (ok && fitW 336196335 [vi2]) 0 [vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PG2Vi : ckTop 336196335 xC2PG2Vi.val = true := by
  decide +kernel

-- xC2L2x: traced 1.46 GB, model compile 2.37 / replay 2.37 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L2x : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    withChk 69090240 true (extW 324 6 27 106616 [931027, 931027] (bias2 cs [(fldAt 0 336196335 xC2PG01Vr.val), (fldAt 0 336196335 xC2PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L2x : ckTop 69090240 xC2L2x.val = true := by
  decide +kernel

-- xC2L3m: traced 0.82 GB, model compile 2.31 / replay 2.27 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3m : {v : Nat // v = bodyC3m true 3 6 27 ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok Mr Mi _ =>
    recB2 0 254452428 (ok && fitW 254452428 [Mr, Mi]) 0 [Mr, Mi]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3m : ckTop 508904856 xC2L3m.val = true := by
  decide +kernel

-- xC2L3mx: traced 0.56 GB, model compile 1.74 / replay 1.71 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3mx : {v : Nat // v = bodyC3m true 3 6 27 ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok _ _ Mx =>
    recB2 0 254452428 (ok && fitW 254452428 [Mx]) 0 [Mx]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3mx : ckTop 254452428 xC2L3mx.val = true := by
  decide +kernel

-- xC2L3rs: traced 1.72 GB, model compile 2.70 / replay 2.70 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3rs : {v : Nat // v = cstL3c 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC3s false true 3 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩ (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) (fldAt 0 254452428 xC2L3m.val) (fldAt 254452428 254452428 xC2L3m.val) (fldAt 0 254452428 xC2L3mx.val) fun v =>
    withChk 34545120 true (extW 324 6 27 106616 [756885] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3rs : ckTop 34545120 xC2L3rs.val = true := by
  decide +kernel

-- xC2L3is: traced 1.84 GB, model compile 2.87 / replay 2.87 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3is : {v : Nat // v = cstL3c 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyC3s true true 3 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩ (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) (fldAt 0 254452428 xC2L3m.val) (fldAt 254452428 254452428 xC2L3m.val) (fldAt 0 254452428 xC2L3mx.val) fun v =>
    withChk 34545120 true (extW 324 6 27 106616 [756885] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3is : ckTop 34545120 xC2L3is.val = true := by
  decide +kernel

-- xC2L4r: traced 1.88 GB, model compile 2.92 / replay 2.92 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4r : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    chainC4c false true 3 6 cs 27 (fldAt 0 336196335 xC2PG01Vr.val) (fldAt 0 336196335 xC2PG2Vi.val) fun v =>
    recB2 34545120 223352319 (true && fitW 223352319 [v]) (extW 324 6 27 106616 [582743] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4r : ckTop 257897439 xC2L4r.val = true := by
  decide +kernel

end Pilot.Nd57
