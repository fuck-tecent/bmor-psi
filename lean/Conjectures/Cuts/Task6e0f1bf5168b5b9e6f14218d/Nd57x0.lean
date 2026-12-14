import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd57x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 57 (xGL2, xGL3, xGL45, xGL67, xR1L2, xR1L3, xR1L45, xR1L67, xC2PF01).

namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 1037642 863499 689356 515214 341070 166928 (Pilot.Q57.wr 0) = true := by
  decide +kernel

-- xGL2: traced 1.52 GB, model compile 4.42 / replay 3.51 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2 : {v : Nat // v = cstU 6 29 1037643 863501 689359 515218 341075 166934 fun cu =>
    bodyG2 6 29 25 cu (Pilot.Q57.wr 1) fun ok f2 =>
    recB2 37103904 361099764 (ok && fitW 361099764 [f2]) (extW 348 6 29 106616 [931027] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2 : ckTop 398203668 xGL2.val = true := by
  decide +kernel

-- xGL3: traced 1.21 GB, model compile 2.40 / replay 2.34 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL3 : {v : Nat // v = cstU 6 29 1037643 863501 689359 515218 341075 166934 fun cu =>
    bodyG3 6 29 25 0 cu (Pilot.Q57.wr 1) (fldAt 37103904 361099764 xGL2.val) fun ok f3 =>
    withChk 37103904 ok (extW 348 6 29 106616 [756885] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL3 : ckTop 37103904 xGL3.val = true := by
  decide +kernel

-- xGL45: traced 1.49 GB, model compile 2.86 / replay 2.78 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL45 : {v : Nat // v = cstU 6 29 1037643 863501 689359 515218 341075 166934 fun cu =>
    bodyG45 6 29 25 cu (Pilot.Q57.wr 1) (fldAt 37103904 361099764 xGL2.val) fun ok f4 f5 f4h f5h =>
    recB2 74207808 118694100 (ok && fitW 118694100 [f4h, f5h]) (extW 348 6 29 106616 [582743, 408602] [f4, f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL45 : ckTop 311596008 xGL45.val = true := by
  decide +kernel

-- xGL67: traced 0.96 GB, model compile 2.01 / replay 1.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL67 : {v : Nat // v = cstU 6 29 1037643 863501 689359 515218 341075 166934 fun cu =>
    bodyG67 6 29 25 cu (fldAt 37103904 361099764 xGL2.val) (fldAt 74207808 118694100 xGL45.val) (fldAt 192901908 118694100 xGL45.val) fun ok f6 f7 =>
    withChk 74207808 ok (extW 348 6 29 106616 [234459, 60318] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL67 : ckTop 74207808 xGL67.val = true := by
  decide +kernel

-- xR1L2: traced 1.56 GB, model compile 4.54 / replay 3.60 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyR2 0 6 27 cs true (Pilot.Q57.wr 2) fun ok f2 =>
    recB2 34545120 336196332 (ok && fitW 336196332 [f2]) (extW 324 6 27 106616 [931027] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 370741452 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.34 GB, model compile 2.87 / replay 2.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyR3 0 6 27 0 cs false (Pilot.Q57.wr 2) (fldAt 34545120 336196332 xR1L2.val) fun ok f3 =>
    withChk 34545120 ok (extW 324 6 27 106616 [756885] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 34545120 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.81 GB, model compile 3.74 / replay 3.65 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyR45 0 6 27 cs true (Pilot.Q57.wr 2) (fldAt 34545120 336196332 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 69090240 110508300 (ok && fitW 110508300 [v4l, f5h]) (extW 324 6 27 106616 [582743, 408602] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 290106840 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 1.12 GB, model compile 2.50 / replay 2.44 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyR67 0 6 27 cs true (fldAt 34545120 336196332 xR1L2.val) (fldAt 69090240 110508300 xR1L45.val) (fldAt 179598540 110508300 xR1L45.val) fun f6 f7 =>
    withChk 69090240 true (extW 324 6 27 106616 [234459, 60318] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 69090240 xR1L67.val = true := by
  decide +kernel

-- xC2PF01: traced 1.51 GB, model compile 3.87 / replay 3.80 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2PF01 : {v : Nat // v = cstL2 6 27 1037643 863501 689359 515218 341075 166934 fun cs =>
    bodyPF01 true 3 6 27 cs ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4) fun ok a1 a2 =>
    recB2 0 336196332 (ok && fitW 336196332 [a1, a2]) 0 [a1, a2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2PF01 : ckTop 672392664 xC2PF01.val = true := by
  decide +kernel

end Pilot.Nd57
