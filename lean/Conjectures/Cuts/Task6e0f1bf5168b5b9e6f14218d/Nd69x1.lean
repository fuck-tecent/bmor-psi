import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd69x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 69 (xR1L2x, xR1L3, xR1L4, xR1L5, xR1L67, xR2L2, xR2L2x, xR2L3, xR2L4).

namespace Pilot.Nd69
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xR1L2x: traced 0.98 GB, model compile 2.23 / replay 2.18 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2x : {v : Nat // v = withChk 48475240 true (extW 572 11 26 84742 [739994] [(fldAt 0 471748992 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2x : ckTop 48475240 xR1L2x.val = true := by
  decide +kernel

-- xR1L3: traced 2.00 GB, model compile 4.07 / replay 3.97 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR3 0 11 26 686325 cs false (Pilot.Q69.wr 2) (fldAt 0 471748992 xR1L2.val) fun ok f3 =>
    withChk 48475240 ok (extW 572 11 26 84742 [601583] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 48475240 xR1L3.val = true := by
  decide +kernel

-- xR1L4: traced 1.82 GB, model compile 3.75 / replay 3.66 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L4 : {v : Nat // v = cstL45 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR4 0 11 26 cs (fldAt 0 471748992 xR1L2.val) fun f4 =>
    recB2 48475240 313406808 (true && fitW 313406808 [f4]) (extW 572 11 26 84742 [463172] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L4 : ckTop 361882048 xR1L4.val = true := by
  decide +kernel

-- xR1L5: traced 1.84 GB, model compile 3.78 / replay 3.69 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L5 : {v : Nat // v = cstL45 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR5 0 11 26 cs true (Pilot.Q69.wr 2) (fldAt 48475240 313406808 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 48475240 155064624 (ok && fitW 155064624 [v4l, f5h]) (extW 572 11 26 84742 [324762] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L5 : ckTop 358604488 xR1L5.val = true := by
  decide +kernel

-- xR1L67: traced 1.58 GB, model compile 3.31 / replay 3.23 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR67 0 11 26 cs true (fldAt 0 471748992 xR1L2.val) (fldAt 48475240 155064624 xR1L5.val) (fldAt 203539864 155064624 xR1L5.val) fun f6 f7 =>
    withChk 96950480 true (extW 572 11 26 84742 [186350, 47940] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 96950480 xR1L67.val = true := by
  decide +kernel

-- xR2L2: traced 1.53 GB, model compile 4.45 / replay 3.53 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2 : {v : Nat // v = cstL2 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR2 0 11 26 cs false (Pilot.Q69.wr 3) fun ok f2 =>
    recB2 0 471748992 (ok && fitW 471748992 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L2 : ckTop 471748992 xR2L2.val = true := by
  decide +kernel

-- xR2L2x: traced 0.98 GB, model compile 2.23 / replay 2.18 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2x : {v : Nat // v = withChk 48475240 true (extW 572 11 26 84742 [739994] [(fldAt 0 471748992 xR2L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L2x : ckTop 48475240 xR2L2x.val = true := by
  decide +kernel

-- xR2L3: traced 2.00 GB, model compile 4.07 / replay 3.97 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L3 : {v : Nat // v = cstL3r 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR3 0 11 26 686325 cs false (Pilot.Q69.wr 3) (fldAt 0 471748992 xR2L2.val) fun ok f3 =>
    withChk 48475240 ok (extW 572 11 26 84742 [601583] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L3 : ckTop 48475240 xR2L3.val = true := by
  decide +kernel

-- xR2L4: traced 1.82 GB, model compile 3.75 / replay 3.66 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L4 : {v : Nat // v = cstL45 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR4 0 11 26 cs (fldAt 0 471748992 xR2L2.val) fun f4 =>
    recB2 48475240 313406808 (true && fitW 313406808 [f4]) (extW 572 11 26 84742 [463172] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L4 : ckTop 361882048 xR2L4.val = true := by
  decide +kernel

end Pilot.Nd69
