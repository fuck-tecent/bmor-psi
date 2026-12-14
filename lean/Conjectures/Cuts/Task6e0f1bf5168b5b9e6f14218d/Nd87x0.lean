import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd87
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd87x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 87 (xGa, xGb, xR1L2, xR1L3, xR1L45, xR1L67, xR2L2, xR2L3, xR2L45, xR2L67, xR3L2, xR3L3, xR3L45).

namespace Pilot.Nd87
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 649929 540855 431781 322708 213633 104560 (Pilot.Q87.wr 0) = true := by
  decide +kernel

-- xGa: traced 1.48 GB, model compile 4.31 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 7 29 649930 540857 431784 322712 213638 104566 fun cu =>
    bodyGa 7 29 25 0 cu (Pilot.Q87.wr 1) fun ok f2 f3 f24 =>
    recB2 54230568 175304304 (ok && fitW 175304304 [f24]) (extW 406 7 29 66782 [583148, 474075] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 229534872 xGa.val = true := by
  decide +kernel

-- xGb: traced 1.16 GB, model compile 2.55 / replay 2.49 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 7 29 649930 540857 431784 322712 213638 104566 fun cu =>
    bodyGb 7 29 25 cu (Pilot.Q87.wr 1) (fldAt 54230568 175304304 xGa.val) fun ok F =>
    withChk 108461136 ok (extW 406 7 29 66782 [365002, 255930, 146856, 37784] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 108461136 xGb.val = true := by
  decide +kernel

-- xR1L2: traced 1.14 GB, model compile 3.44 / replay 2.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR2 0 7 27 cs false (Pilot.Q87.wr 2) fun ok f2 =>
    recB2 25245388 245673540 (ok && fitW 245673540 [f2]) (extW 378 7 27 66782 [583148] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 270918928 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 0.98 GB, model compile 2.23 / replay 2.18 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR3 0 7 27 0 cs false (Pilot.Q87.wr 2) (fldAt 25245388 245673540 xR1L2.val) fun ok f3 =>
    withChk 25245388 ok (extW 378 7 27 66782 [474075] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 25245388 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.33 GB, model compile 2.86 / replay 2.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR45 0 7 27 cs false (Pilot.Q87.wr 2) (fldAt 25245388 245673540 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 50490776 80755164 (ok && fitW 80755164 [v4l, f5h]) (extW 378 7 27 66782 [365002, 255930] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 212001104 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 0.82 GB, model compile 1.95 / replay 1.90 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR67 0 7 27 cs false (fldAt 25245388 245673540 xR1L2.val) (fldAt 50490776 80755164 xR1L45.val) (fldAt 131245940 80755164 xR1L45.val) fun f6 f7 =>
    withChk 50490776 true (extW 378 7 27 66782 [146856, 37784] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 50490776 xR1L67.val = true := by
  decide +kernel

-- xR2L2: traced 1.14 GB, model compile 3.44 / replay 2.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2 : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR2 0 7 27 cs false (Pilot.Q87.wr 3) fun ok f2 =>
    recB2 25245388 245673540 (ok && fitW 245673540 [f2]) (extW 378 7 27 66782 [583148] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L2 : ckTop 270918928 xR2L2.val = true := by
  decide +kernel

-- xR2L3: traced 0.98 GB, model compile 2.23 / replay 2.18 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L3 : {v : Nat // v = cstL3r 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR3 0 7 27 0 cs true (Pilot.Q87.wr 3) (fldAt 25245388 245673540 xR2L2.val) fun ok f3 =>
    withChk 25245388 ok (extW 378 7 27 66782 [474075] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L3 : ckTop 25245388 xR2L3.val = true := by
  decide +kernel

-- xR2L45: traced 1.33 GB, model compile 2.86 / replay 2.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45 : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR45 0 7 27 cs true (Pilot.Q87.wr 3) (fldAt 25245388 245673540 xR2L2.val) fun ok f4 f5 v4l f5h =>
    recB2 50490776 80755164 (ok && fitW 80755164 [v4l, f5h]) (extW 378 7 27 66782 [365002, 255930] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L45 : ckTop 212001104 xR2L45.val = true := by
  decide +kernel

-- xR2L67: traced 0.82 GB, model compile 1.95 / replay 1.90 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L67 : {v : Nat // v = cstL67 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR67 0 7 27 cs true (fldAt 25245388 245673540 xR2L2.val) (fldAt 50490776 80755164 xR2L45.val) (fldAt 131245940 80755164 xR2L45.val) fun f6 f7 =>
    withChk 50490776 true (extW 378 7 27 66782 [146856, 37784] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2L67 : ckTop 50490776 xR2L67.val = true := by
  decide +kernel

-- xR3L2: traced 1.14 GB, model compile 3.44 / replay 2.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2 : {v : Nat // v = cstL2 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR2 0 7 27 cs false (Pilot.Q87.wr 4) fun ok f2 =>
    recB2 25245388 245673540 (ok && fitW 245673540 [f2]) (extW 378 7 27 66782 [583148] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L2 : ckTop 270918928 xR3L2.val = true := by
  decide +kernel

-- xR3L3: traced 0.98 GB, model compile 2.23 / replay 2.18 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L3 : {v : Nat // v = cstL3r 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR3 0 7 27 0 cs true (Pilot.Q87.wr 4) (fldAt 25245388 245673540 xR3L2.val) fun ok f3 =>
    withChk 25245388 ok (extW 378 7 27 66782 [474075] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L3 : ckTop 25245388 xR3L3.val = true := by
  decide +kernel

-- xR3L45: traced 1.33 GB, model compile 2.86 / replay 2.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45 : {v : Nat // v = cstL45 7 27 649930 540857 431784 322712 213638 104566 fun cs =>
    bodyR45 0 7 27 cs true (Pilot.Q87.wr 4) (fldAt 25245388 245673540 xR3L2.val) fun ok f4 f5 v4l f5h =>
    recB2 50490776 80755164 (ok && fitW 80755164 [v4l, f5h]) (extW 378 7 27 66782 [365002, 255930] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L45 : ckTop 212001104 xR3L45.val = true := by
  decide +kernel

end Pilot.Nd87
