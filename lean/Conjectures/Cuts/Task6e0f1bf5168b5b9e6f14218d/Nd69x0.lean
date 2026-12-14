import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd69x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 69 (xGL2, xGL2x, xGL3, xGL4, xGL5, xGL67, xR1L2).

namespace Pilot.Nd69
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 824735 686323 547911 409500 271087 132676 (Pilot.Q69.wr 0) = true := by
  decide +kernel

-- xGL2: traced 1.47 GB, model compile 4.30 / replay 3.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2 : {v : Nat // v = cstU 11 29 824736 686325 547914 409504 271092 132682 fun cu =>
    bodyG2 11 29 24 cu (Pilot.Q69.wr 1) fun ok f2 =>
    recB2 0 526181568 (ok && fitW 526181568 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2 : ckTop 526181568 xGL2.val = true := by
  decide +kernel

-- xGL2x: traced 1.09 GB, model compile 2.21 / replay 2.16 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL2x : {v : Nat // v = withChk 54068212 true (extW 638 11 29 84742 [739994] [(fldAt 0 526181568 xGL2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL2x : ckTop 54068212 xGL2x.val = true := by
  decide +kernel

-- xGL3: traced 2.15 GB, model compile 3.91 / replay 3.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL3 : {v : Nat // v = cstU 11 29 824736 686325 547914 409504 271092 132682 fun cu =>
    bodyG3 11 29 24 312000 cu (Pilot.Q69.wr 1) (fldAt 0 526181568 xGL2.val) fun ok f3 =>
    withChk 54068212 ok (extW 638 11 29 84742 [601583] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL3 : ckTop 54068212 xGL3.val = true := by
  decide +kernel

-- xGL4: traced 1.57 GB, model compile 2.98 / replay 2.90 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL4 : {v : Nat // v = cstU 11 29 824736 686325 547914 409504 271092 132682 fun cu =>
    bodyG4 11 29 24 cu (fldAt 0 526181568 xGL2.val) fun ok f4 =>
    recB2 54068212 349569132 (ok && fitW 349569132 [f4]) (extW 638 11 29 84742 [463172] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL4 : ckTop 403637344 xGL4.val = true := by
  decide +kernel

-- xGL5: traced 1.50 GB, model compile 2.86 / replay 2.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL5 : {v : Nat // v = cstU 11 29 824736 686325 547914 409504 271092 132682 fun cu =>
    bodyG5 11 29 24 cu (Pilot.Q69.wr 1) (fldAt 54068212 349569132 xGL4.val) fun ok f5 f4h f5h =>
    recB2 54068212 172956696 (ok && fitW 172956696 [f4h, f5h]) (extW 638 11 29 84742 [324762] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL5 : ckTop 399981604 xGL5.val = true := by
  decide +kernel

-- xGL67: traced 1.40 GB, model compile 2.70 / replay 2.63 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGL67 : {v : Nat // v = cstU 11 29 824736 686325 547914 409504 271092 132682 fun cu =>
    bodyG67 11 29 24 cu (fldAt 0 526181568 xGL2.val) (fldAt 54068212 172956696 xGL5.val) (fldAt 227024908 172956696 xGL5.val) fun ok f6 f7 =>
    withChk 108136424 ok (extW 638 11 29 84742 [186350, 47940] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGL67 : ckTop 108136424 xGL67.val = true := by
  decide +kernel

-- xR1L2: traced 1.53 GB, model compile 4.45 / replay 3.53 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2 : {v : Nat // v = cstL2 11 26 824736 686325 547914 409504 271092 132682 fun cs =>
    bodyR2 0 11 26 cs true (Pilot.Q69.wr 2) fun ok f2 =>
    recB2 0 471748992 (ok && fitW 471748992 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1L2 : ckTop 471748992 xR1L2.val = true := by
  decide +kernel

end Pilot.Nd69
