import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd93
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd93x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 93 (xGL2, xGL3, xGL45, xGL67, xR1L2, xR1L3, xR1L45, xR1L67).

namespace Pilot.Nd93
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 618552 514743 410934 307126 203316 99508 (Pilot.Q93.wr 0) = true := by
  decide +kernel

-- xGL2: traced 1.51 GB, model compile 4.39 / replay 3.49 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2 : {v : Nat // v = cstU 10 29 618553 514745 410937 307130 203321 99514 fun cu =>
    bodyG2 10 29 25 cu (Pilot.Q93.wr 1) fun ok f2 =>
    recB2 36866200 358760740 (ok && fitW 358760740 [f2]) (extW 580 10 29 63558 [554995] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2 : ckTop 395626940 xGL2.val = true := by
  decide +kernel

-- xGL3: traced 1.20 GB, model compile 2.39 / replay 2.33 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL3 : {v : Nat // v = cstU 10 29 618553 514745 410937 307130 203321 99514 fun cu =>
    bodyG3 10 29 25 0 cu (Pilot.Q93.wr 1) (fldAt 36866200 358760740 xGL2.val) fun ok f3 =>
    withChk 36866200 ok (extW 580 10 29 63558 [451187] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL3 : ckTop 36866200 xGL3.val = true := by
  decide +kernel

-- xGL45: traced 1.48 GB, model compile 2.83 / replay 2.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL45 : {v : Nat // v = cstU 10 29 618553 514745 410937 307130 203321 99514 fun cu =>
    bodyG45 10 29 25 cu (Pilot.Q93.wr 1) (fldAt 36866200 358760740 xGL2.val) fun ok f4 f5 f4h f5h =>
    recB2 73732400 117926180 (ok && fitW 117926180 [f4h, f5h]) (extW 580 10 29 63558 [347379, 243572] [f4, f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL45 : ckTop 309584760 xGL45.val = true := by
  decide +kernel

-- xGL67: traced 0.94 GB, model compile 1.97 / replay 1.92 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL67 : {v : Nat // v = cstU 10 29 618553 514745 410937 307130 203321 99514 fun cu =>
    bodyG67 10 29 25 cu (fldAt 36866200 358760740 xGL2.val) (fldAt 73732400 117926180 xGL45.val) (fldAt 191658580 117926180 xGL45.val) fun ok f6 f7 =>
    withChk 73732400 ok (extW 580 10 29 63558 [139763, 35956] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL67 : ckTop 73732400 xGL67.val = true := by
  decide +kernel

-- xR1L2: traced 1.55 GB, model compile 4.51 / replay 3.58 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyR2 0 10 27 cs false (Pilot.Q93.wr 2) fun ok f2 =>
    recB2 34323880 334018620 (ok && fitW 334018620 [f2]) (extW 540 10 27 63558 [554995] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 368342500 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.33 GB, model compile 2.86 / replay 2.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyR3 0 10 27 0 cs false (Pilot.Q93.wr 2) (fldAt 34323880 334018620 xR1L2.val) fun ok f3 =>
    withChk 34323880 ok (extW 540 10 27 63558 [451187] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 34323880 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.80 GB, model compile 3.71 / replay 3.62 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyR45 0 10 27 cs false (Pilot.Q93.wr 2) (fldAt 34323880 334018620 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 68647760 109793340 (ok && fitW 109793340 [v4l, f5h]) (extW 540 10 27 63558 [347379, 243572] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 288234440 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 1.12 GB, model compile 2.48 / replay 2.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 10 27 618553 514745 410937 307130 203321 99514 fun cs =>
    bodyR67 0 10 27 cs false (fldAt 34323880 334018620 xR1L2.val) (fldAt 68647760 109793340 xR1L45.val) (fldAt 178441100 109793340 xR1L45.val) fun f6 f7 =>
    withChk 68647760 true (extW 540 10 27 63558 [139763, 35956] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 68647760 xR1L67.val = true := by
  decide +kernel

end Pilot.Nd93
