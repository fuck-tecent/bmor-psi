import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd81x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 81 (xGL2, xGL3, xGL45, xGL67, xR1L2, xR1L3, xR1L45, xR1L67).

namespace Pilot.Nd81
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 748537 622913 497289 371666 246041 120418 (Pilot.Q81.wr 0) = true := by
  decide +kernel

-- xGL2: traced 1.64 GB, model compile 4.74 / replay 3.76 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2 : {v : Nat // v = cstU 9 29 748538 622915 497292 371670 246046 120424 fun cu =>
    bodyG2 9 29 25 cu (Pilot.Q81.wr 1) fun ok f2 =>
    recB2 40150890 390736836 (ok && fitW 390736836 [f2]) (extW 522 9 29 76913 [671625] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2 : ckTop 430887726 xGL2.val = true := by
  decide +kernel

-- xGL3: traced 1.31 GB, model compile 2.57 / replay 2.50 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL3 : {v : Nat // v = cstU 9 29 748538 622915 497292 371670 246046 120424 fun cu =>
    bodyG3 9 29 25 0 cu (Pilot.Q81.wr 1) (fldAt 40150890 390736836 xGL2.val) fun ok f3 =>
    withChk 40150890 ok (extW 522 9 29 76913 [546002] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL3 : ckTop 40150890 xGL3.val = true := by
  decide +kernel

-- xGL45: traced 1.61 GB, model compile 3.05 / replay 2.97 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL45 : {v : Nat // v = cstU 9 29 748538 622915 497292 371670 246046 120424 fun cu =>
    bodyG45 9 29 25 cu (Pilot.Q81.wr 1) (fldAt 40150890 390736836 xGL2.val) fun ok f4 f5 f4h f5h =>
    recB2 80301780 128436012 (ok && fitW 128436012 [f4h, f5h]) (extW 522 9 29 76913 [420379, 294757] [f4, f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL45 : ckTop 337173804 xGL45.val = true := by
  decide +kernel

-- xGL67: traced 1.02 GB, model compile 2.10 / replay 2.05 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL67 : {v : Nat // v = cstU 9 29 748538 622915 497292 371670 246046 120424 fun cu =>
    bodyG67 9 29 25 cu (fldAt 40150890 390736836 xGL2.val) (fldAt 80301780 128436012 xGL45.val) (fldAt 208737792 128436012 xGL45.val) fun ok f6 f7 =>
    withChk 80301780 ok (extW 522 9 29 76913 [169133, 43511] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL67 : ckTop 80301780 xGL67.val = true := by
  decide +kernel

-- xR1L2: traced 1.69 GB, model compile 4.87 / replay 3.86 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyR2 0 9 27 cs true (Pilot.Q81.wr 2) fun ok f2 =>
    recB2 37382022 363789468 (ok && fitW 363789468 [f2]) (extW 486 9 27 76913 [671625] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 401171490 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.45 GB, model compile 3.07 / replay 3.00 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyR3 0 9 27 0 cs false (Pilot.Q81.wr 2) (fldAt 37382022 363789468 xR1L2.val) fun ok f3 =>
    withChk 37382022 ok (extW 486 9 27 76913 [546002] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 37382022 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.97 GB, model compile 4.01 / replay 3.91 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyR45 0 9 27 cs true (Pilot.Q81.wr 2) (fldAt 37382022 363789468 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 74764044 119578356 (ok && fitW 119578356 [v4l, f5h]) (extW 486 9 27 76913 [420379, 294757] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 313920756 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 1.22 GB, model compile 2.66 / replay 2.60 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyR67 0 9 27 cs true (fldAt 37382022 363789468 xR1L2.val) (fldAt 74764044 119578356 xR1L45.val) (fldAt 194342400 119578356 xR1L45.val) fun f6 f7 =>
    withChk 74764044 true (extW 486 9 27 76913 [169133, 43511] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 74764044 xR1L67.val = true := by
  decide +kernel

end Pilot.Nd81
