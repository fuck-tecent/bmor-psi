import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd99x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 99 (xGL2, xGL3, xGL45, xGL67, xR1L2, xR1L3, xR1L45, xR1L67).

namespace Pilot.Nd99
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 624155 519406 414657 309909 205159 100411 (Pilot.Q99.wr 0) = true := by
  decide +kernel

-- xGL2: traced 1.52 GB, model compile 4.43 / replay 3.51 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2 : {v : Nat // v = cstU 10 29 624156 519408 414660 309913 205164 100417 fun cu =>
    bodyG2 10 29 25 cu (Pilot.Q99.wr 1) fun ok f2 =>
    recB2 37200280 362010480 (ok && fitW 362010480 [f2]) (extW 580 10 29 64134 [560022] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2 : ckTop 399210760 xGL2.val = true := by
  decide +kernel

-- xGL3: traced 1.21 GB, model compile 2.41 / replay 2.35 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL3 : {v : Nat // v = cstU 10 29 624156 519408 414660 309913 205164 100417 fun cu =>
    bodyG3 10 29 25 0 cu (Pilot.Q99.wr 1) (fldAt 37200280 362010480 xGL2.val) fun ok f3 =>
    withChk 37200280 ok (extW 580 10 29 64134 [455274] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL3 : ckTop 37200280 xGL3.val = true := by
  decide +kernel

-- xGL45: traced 1.49 GB, model compile 2.86 / replay 2.78 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL45 : {v : Nat // v = cstU 10 29 624156 519408 414660 309913 205164 100417 fun cu =>
    bodyG45 10 29 25 cu (Pilot.Q99.wr 1) (fldAt 37200280 362010480 xGL2.val) fun ok f4 f5 f4h f5h =>
    recB2 74400560 118995120 (ok && fitW 118995120 [f4h, f5h]) (extW 580 10 29 64134 [350526, 245779] [f4, f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL45 : ckTop 312390800 xGL45.val = true := by
  decide +kernel

-- xGL67: traced 0.93 GB, model compile 1.95 / replay 1.91 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL67 : {v : Nat // v = cstU 10 29 624156 519408 414660 309913 205164 100417 fun cu =>
    bodyG67 10 29 25 cu (fldAt 37200280 362010480 xGL2.val) (fldAt 74400560 118995120 xGL45.val) (fldAt 193395680 118995120 xGL45.val) fun ok f6 f7 =>
    withChk 74400560 ok (extW 580 10 29 64134 [141030, 36283] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL67 : ckTop 74400560 xGL67.val = true := by
  decide +kernel

-- xR1L2: traced 1.57 GB, model compile 4.55 / replay 3.61 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyR2 0 10 27 cs true (Pilot.Q99.wr 2) fun ok f2 =>
    recB2 34634920 337044240 (ok && fitW 337044240 [f2]) (extW 540 10 27 64134 [560022] [f2]) [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 371679160 xR1L2.val = true := by
  decide +kernel

-- xR1L3: traced 1.34 GB, model compile 2.88 / replay 2.82 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L3 : {v : Nat // v = cstL3r 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyR3 0 10 27 0 cs true (Pilot.Q99.wr 2) (fldAt 34634920 337044240 xR1L2.val) fun ok f3 =>
    withChk 34634920 ok (extW 540 10 27 64134 [455274] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L3 : ckTop 34634920 xR1L3.val = true := by
  decide +kernel

-- xR1L45: traced 1.82 GB, model compile 3.75 / replay 3.66 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45 : {v : Nat // v = cstL45 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyR45 0 10 27 cs false (Pilot.Q99.wr 2) (fldAt 34634920 337044240 xR1L2.val) fun ok f4 f5 v4l f5h =>
    recB2 69269840 110788560 (ok && fitW 110788560 [v4l, f5h]) (extW 540 10 27 64134 [350526, 245779] [f4, f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L45 : ckTop 290846960 xR1L45.val = true := by
  decide +kernel

-- xR1L67: traced 1.13 GB, model compile 2.50 / replay 2.44 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L67 : {v : Nat // v = cstL67 10 27 624156 519408 414660 309913 205164 100417 fun cs =>
    bodyR67 0 10 27 cs false (fldAt 34634920 337044240 xR1L2.val) (fldAt 69269840 110788560 xR1L45.val) (fldAt 180058400 110788560 xR1L45.val) fun f6 f7 =>
    withChk 69269840 true (extW 540 10 27 64134 [141030, 36283] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L67 : ckTop 69269840 xR1L67.val = true := by
  decide +kernel

end Pilot.Nd99
