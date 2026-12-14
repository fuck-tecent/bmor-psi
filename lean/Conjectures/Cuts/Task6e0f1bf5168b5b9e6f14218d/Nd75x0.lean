import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd75x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 75 (xGa, xGb, xR1L2, xR1L3, xR1L45, xR1L67, xR2L2, xR2L3, xR2L45, xR2L67, xR3L2, xR3L3, xR3L45).

namespace Pilot.Nd75
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 943515 785169 626823 468478 310131 151786 (Pilot.Q75.wr 0) = true := by
  decide +kernel

-- xGa: traced 1.53 GB, model compile 4.45 / replay 3.53 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 5 29 943516 785171 626826 468482 310136 151792 fun cu =>
    bodyGa 5 29 25 0 cu (Pilot.Q75.wr 1) fun ok f2 f3 f24 =>
    recB2 56231240 181779540 (ok && fitW 181779540 [f24]) (extW 290 5 29 96946 [846570, 688225] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 238010780 xGa.val = true := by
  decide +kernel

-- xGb: traced 1.21 GB, model compile 2.65 / replay 2.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 5 29 943516 785171 626826 468482 310136 151792 fun cu =>
    bodyGb 5 29 25 cu (Pilot.Q75.wr 1) (fldAt 56231240 181779540 xGa.val) fun ok F =>
    withChk 112462480 ok (extW 290 5 29 96946 [529880, 371536, 213190, 54846] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 112462480 xGb.val = true := by
  decide +kernel

-- xR1L2: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR2 0 5 27 cs false (Pilot.Q75.wr 2) fun ok f2 =>
    recB2 26176700 254749320 (ok && fitW 254749320 [f2]) (extW 270 5 27 96946 [846570] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 280926020 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.01 GB, model compile 2.29 / replay 2.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR3 0 5 27 0 cs false (Pilot.Q75.wr 2) (fldAt 26176700 254749320 xR1L2.val) fun ok f3 =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 26176700 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.38 GB, model compile 2.95 / replay 2.88 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR45 0 5 27 cs false (Pilot.Q75.wr 2) (fldAt 26176700 254749320 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52353400 83736720 (ok && fitW 83736720 [v4l, f5h]) (extW 270 5 27 96946 [529880, 371536] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 219826840 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 0.85 GB, model compile 2.01 / replay 1.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR67 0 5 27 cs false (fldAt 26176700 254749320 xR1L2.val) (fldAt 52353400 83736720 xR1L45.val) (fldAt 136090120 83736720 xR1L45.val) fun f6 f7 =>
    withChk 52353400 true (extW 270 5 27 96946 [213190, 54846] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 52353400 xR1L67.val = true := by
  decide +kernel

-- xR2L2: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2 : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR2 0 5 27 cs false (Pilot.Q75.wr 3) fun ok f2 =>
    recB2 26176700 254749320 (ok && fitW 254749320 [f2]) (extW 270 5 27 96946 [846570] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L2 : ckTop 280926020 xR2L2.val = true := by
  decide +kernel

-- xR2L3: traced 1.01 GB, model compile 2.29 / replay 2.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L3 : {v : Nat // v = cstL3r 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR3 0 5 27 0 cs true (Pilot.Q75.wr 3) (fldAt 26176700 254749320 xR2L2.val) fun ok f3 =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L3 : ckTop 26176700 xR2L3.val = true := by
  decide +kernel

-- xR2L45: traced 1.38 GB, model compile 2.95 / replay 2.88 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45 : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR45 0 5 27 cs false (Pilot.Q75.wr 3) (fldAt 26176700 254749320 xR2L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52353400 83736720 (ok && fitW 83736720 [v4l, f5h]) (extW 270 5 27 96946 [529880, 371536] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L45 : ckTop 219826840 xR2L45.val = true := by
  decide +kernel

-- xR2L67: traced 0.85 GB, model compile 2.01 / replay 1.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L67 : {v : Nat // v = cstL67 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR67 0 5 27 cs false (fldAt 26176700 254749320 xR2L2.val) (fldAt 52353400 83736720 xR2L45.val) (fldAt 136090120 83736720 xR2L45.val) fun f6 f7 =>
    withChk 52353400 true (extW 270 5 27 96946 [213190, 54846] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L67 : ckTop 52353400 xR2L67.val = true := by
  decide +kernel

-- xR3L2: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2 : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR2 0 5 27 cs true (Pilot.Q75.wr 4) fun ok f2 =>
    recB2 26176700 254749320 (ok && fitW 254749320 [f2]) (extW 270 5 27 96946 [846570] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L2 : ckTop 280926020 xR3L2.val = true := by
  decide +kernel

-- xR3L3: traced 1.01 GB, model compile 2.29 / replay 2.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L3 : {v : Nat // v = cstL3r 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR3 0 5 27 0 cs true (Pilot.Q75.wr 4) (fldAt 26176700 254749320 xR3L2.val) fun ok f3 =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L3 : ckTop 26176700 xR3L3.val = true := by
  decide +kernel

-- xR3L45: traced 1.38 GB, model compile 2.95 / replay 2.88 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45 : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR45 0 5 27 cs true (Pilot.Q75.wr 4) (fldAt 26176700 254749320 xR3L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52353400 83736720 (ok && fitW 83736720 [v4l, f5h]) (extW 270 5 27 96946 [529880, 371536] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L45 : ckTop 219826840 xR3L45.val = true := by
  decide +kernel

end Pilot.Nd75
