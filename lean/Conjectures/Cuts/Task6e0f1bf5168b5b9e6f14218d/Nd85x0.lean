import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd85
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd85x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 85 (xGa, xGb, xR1a, xR1b, xR2a, xR2b, xR3a, xR3b).

namespace Pilot.Nd85
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 567007 471849 376691 281534 186375 91218 (Pilot.Q85.wr 0) = true := by
  decide +kernel

-- xGa: traced 1.47 GB, model compile 4.29 / replay 3.41 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 8 29 567008 471851 376694 281538 186380 91224 fun cu =>
    bodyGa 8 29 25 0 cu (Pilot.Q85.wr 1) fun ok f2 f3 f24 =>
    recB2 54072160 174786016 (ok && fitW 174786016 [f24]) (extW 464 8 29 58263 [508745, 413588] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 228858176 xGa.val = true := by
  decide +kernel

-- xGb: traced 1.15 GB, model compile 2.54 / replay 2.49 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 8 29 567008 471851 376694 281538 186380 91224 fun cu =>
    bodyGb 8 29 25 cu (Pilot.Q85.wr 1) (fldAt 54072160 174786016 xGa.val) fun ok F =>
    withChk 108144320 ok (extW 464 8 29 58263 [318431, 223275, 128117, 32961] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 108144320 xGb.val = true := by
  decide +kernel

-- xR1a: traced 1.74 GB, model compile 4.99 / replay 3.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1a : {v : Nat // v = cstL3 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRa 1 8 27 0 cs true false (Pilot.Q85.wr 2) fun ok f2 f3 v24 =>
    recB2 50343328 162731808 (ok && fitW 162731808 [v24]) (extW 432 8 27 58263 [508745, 413588] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1a : ckTop 213075136 xR1a.val = true := by
  decide +kernel

-- xR1b: traced 1.45 GB, model compile 3.08 / replay 3.01 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1b : {v : Nat // v = cstL47 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRb 1 8 27 cs false (Pilot.Q85.wr 2) (fldAt 50343328 162731808 xR1a.val) fun ok F =>
    withChk 100686656 ok (extW 432 8 27 58263 [318431, 223275, 128117, 32961] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1b : ckTop 100686656 xR1b.val = true := by
  decide +kernel

-- xR2a: traced 1.74 GB, model compile 4.99 / replay 3.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2a : {v : Nat // v = cstL3 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRa 0 8 27 0 cs true true (Pilot.Q85.wr 3) fun ok f2 f3 v24 =>
    recB2 50343328 162731808 (ok && fitW 162731808 [v24]) (extW 432 8 27 58263 [508745, 413588] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2a : ckTop 213075136 xR2a.val = true := by
  decide +kernel

-- xR2b: traced 1.45 GB, model compile 3.08 / replay 3.01 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2b : {v : Nat // v = cstL47 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRb 0 8 27 cs true (Pilot.Q85.wr 3) (fldAt 50343328 162731808 xR2a.val) fun ok F =>
    withChk 100686656 ok (extW 432 8 27 58263 [318431, 223275, 128117, 32961] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2b : ckTop 100686656 xR2b.val = true := by
  decide +kernel

-- xR3a: traced 1.74 GB, model compile 4.99 / replay 3.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3a : {v : Nat // v = cstL3 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRa 1 8 27 0 cs true true (Pilot.Q85.wr 4) fun ok f2 f3 v24 =>
    recB2 50343328 162731808 (ok && fitW 162731808 [v24]) (extW 432 8 27 58263 [508745, 413588] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3a : ckTop 213075136 xR3a.val = true := by
  decide +kernel

-- xR3b: traced 1.45 GB, model compile 3.08 / replay 3.01 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3b : {v : Nat // v = cstL47 8 27 567008 471851 376694 281538 186380 91224 fun cs =>
    bodyRb 1 8 27 cs true (Pilot.Q85.wr 4) (fldAt 50343328 162731808 xR3a.val) fun ok F =>
    withChk 100686656 ok (extW 432 8 27 58263 [318431, 223275, 128117, 32961] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3b : ckTop 100686656 xR3b.val = true := by
  decide +kernel

end Pilot.Nd85
