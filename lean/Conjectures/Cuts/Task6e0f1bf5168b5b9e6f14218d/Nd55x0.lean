import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd55x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 55 (xGa, xGb, xR1L2, xR1L3, xR1L45, xR1L67, xR2L2, xR2L3, xR2L45, xR2L67, xR3L2, xR3L3, xR3L45).

namespace Pilot.Nd55
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 939033 781439 623845 466252 308657 151064 (Pilot.Q55.wr 0) = true := by
  decide +kernel

-- xGa: traced 1.52 GB, model compile 4.43 / replay 3.52 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 5 29 939034 781441 623848 466256 308662 151070 fun cu =>
    bodyGa 5 29 25 0 cu (Pilot.Q55.wr 1) fun ok f2 f3 f24 =>
    recB2 55964440 180915920 (ok && fitW 180915920 [f24]) (extW 290 5 29 96486 [842548, 684955] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 236880360 xGa.val = true := by
  decide +kernel

-- xGb: traced 1.21 GB, model compile 2.64 / replay 2.58 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 5 29 939034 781441 623848 466256 308662 151070 fun cu =>
    bodyGb 5 29 25 cu (Pilot.Q55.wr 1) (fldAt 55964440 180915920 xGa.val) fun ok F =>
    withChk 111928880 ok (extW 290 5 29 96486 [527362, 369770, 212176, 54584] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 111928880 xGb.val = true := by
  decide +kernel

-- xR1L2: traced 1.18 GB, model compile 3.54 / replay 2.83 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR2 0 5 27 cs true (Pilot.Q55.wr 2) fun ok f2 =>
    recB2 26052500 253539180 (ok && fitW 253539180 [f2]) (extW 270 5 27 96486 [842548] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 279591680 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.01 GB, model compile 2.28 / replay 2.23 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR3 0 5 27 0 cs false (Pilot.Q55.wr 2) (fldAt 26052500 253539180 xR1L2.val) fun ok f3 =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 26052500 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.37 GB, model compile 2.93 / replay 2.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR45 0 5 27 cs true (Pilot.Q55.wr 2) (fldAt 26052500 253539180 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52105000 83338740 (ok && fitW 83338740 [v4l, f5h]) (extW 270 5 27 96486 [527362, 369770] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 218782480 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 0.85 GB, model compile 2.00 / replay 1.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR67 0 5 27 cs true (fldAt 26052500 253539180 xR1L2.val) (fldAt 52105000 83338740 xR1L45.val) (fldAt 135443740 83338740 xR1L45.val) fun f6 f7 =>
    withChk 52105000 true (extW 270 5 27 96486 [212176, 54584] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 52105000 xR1L67.val = true := by
  decide +kernel

-- xR2L2: traced 1.18 GB, model compile 3.54 / replay 2.83 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2 : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR2 0 5 27 cs false (Pilot.Q55.wr 3) fun ok f2 =>
    recB2 26052500 253539180 (ok && fitW 253539180 [f2]) (extW 270 5 27 96486 [842548] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L2 : ckTop 279591680 xR2L2.val = true := by
  decide +kernel

-- xR2L3: traced 1.01 GB, model compile 2.28 / replay 2.23 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L3 : {v : Nat // v = cstL3r 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR3 0 5 27 0 cs false (Pilot.Q55.wr 3) (fldAt 26052500 253539180 xR2L2.val) fun ok f3 =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L3 : ckTop 26052500 xR2L3.val = true := by
  decide +kernel

-- xR2L45: traced 1.37 GB, model compile 2.93 / replay 2.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45 : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR45 0 5 27 cs false (Pilot.Q55.wr 3) (fldAt 26052500 253539180 xR2L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52105000 83338740 (ok && fitW 83338740 [v4l, f5h]) (extW 270 5 27 96486 [527362, 369770] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L45 : ckTop 218782480 xR2L45.val = true := by
  decide +kernel

-- xR2L67: traced 0.85 GB, model compile 2.00 / replay 1.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L67 : {v : Nat // v = cstL67 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR67 0 5 27 cs false (fldAt 26052500 253539180 xR2L2.val) (fldAt 52105000 83338740 xR2L45.val) (fldAt 135443740 83338740 xR2L45.val) fun f6 f7 =>
    withChk 52105000 true (extW 270 5 27 96486 [212176, 54584] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L67 : ckTop 52105000 xR2L67.val = true := by
  decide +kernel

-- xR3L2: traced 1.18 GB, model compile 3.54 / replay 2.83 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2 : {v : Nat // v = cstL2 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR2 0 5 27 cs false (Pilot.Q55.wr 4) fun ok f2 =>
    recB2 26052500 253539180 (ok && fitW 253539180 [f2]) (extW 270 5 27 96486 [842548] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L2 : ckTop 279591680 xR3L2.val = true := by
  decide +kernel

-- xR3L3: traced 1.01 GB, model compile 2.28 / replay 2.23 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L3 : {v : Nat // v = cstL3r 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR3 0 5 27 0 cs true (Pilot.Q55.wr 4) (fldAt 26052500 253539180 xR3L2.val) fun ok f3 =>
    withChk 26052500 ok (extW 270 5 27 96486 [684955] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L3 : ckTop 26052500 xR3L3.val = true := by
  decide +kernel

-- xR3L45: traced 1.37 GB, model compile 2.93 / replay 2.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45 : {v : Nat // v = cstL45 5 27 939034 781441 623848 466256 308662 151070 fun cs =>
    bodyR45 0 5 27 cs true (Pilot.Q55.wr 4) (fldAt 26052500 253539180 xR3L2.val) fun ok f4 f5 v4l f5h =>
    recB2 52105000 83338740 (ok && fitW 83338740 [v4l, f5h]) (extW 270 5 27 96486 [527362, 369770] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L45 : ckTop 218782480 xR3L45.val = true := by
  decide +kernel

end Pilot.Nd55
