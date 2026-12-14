import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd95x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 95 (xGa, xGb, xR1a, xR1b, xR2a, xR2b, xR3a, xR3b).

namespace Pilot.Nd95
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 30 502015 417765 333515 249266 165015 80766 (Pilot.Q95.wr 0) = true := by
  decide +kernel

-- xGa: traced 1.51 GB, model compile 4.40 / replay 3.50 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 9 30 502016 417767 333518 249270 165020 80772 fun cu =>
    bodyGa 9 30 25 0 cu (Pilot.Q95.wr 1) fun ok f2 f3 f24 =>
    recB2 55716408 180099720 (ok && fitW 180099720 [f24]) (extW 540 9 30 51585 [450431, 366182] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 235816128 xGa.val = true := by
  decide +kernel

-- xGb: traced 1.18 GB, model compile 2.60 / replay 2.54 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 9 30 502016 417767 333518 249270 165020 80772 fun cu =>
    bodyGb 9 30 25 cu (Pilot.Q95.wr 1) (fldAt 55716408 180099720 xGa.val) fun ok F =>
    withChk 111432816 ok (extW 540 9 30 51585 [281933, 197685, 113435, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 111432816 xGb.val = true := by
  decide +kernel

-- xR1a: traced 1.73 GB, model compile 4.97 / replay 3.93 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1a : {v : Nat // v = cstL3 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRa 0 9 27 0 cs false true (Pilot.Q95.wr 2) fun ok f2 f3 v24 =>
    recB2 50145228 162089748 (ok && fitW 162089748 [v24]) (extW 486 9 27 51585 [450431, 366182] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1a : ckTop 212234976 xR1a.val = true := by
  decide +kernel

-- xR1b: traced 1.44 GB, model compile 3.07 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1b : {v : Nat // v = cstL47 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRb 0 9 27 cs true (Pilot.Q95.wr 2) (fldAt 50145228 162089748 xR1a.val) fun ok F =>
    withChk 100290456 ok (extW 486 9 27 51585 [281933, 197685, 113435, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1b : ckTop 100290456 xR1b.val = true := by
  decide +kernel

-- xR2a: traced 1.73 GB, model compile 4.97 / replay 3.93 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2a : {v : Nat // v = cstL3 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRa 0 9 27 0 cs false false (Pilot.Q95.wr 3) fun ok f2 f3 v24 =>
    recB2 50145228 162089748 (ok && fitW 162089748 [v24]) (extW 486 9 27 51585 [450431, 366182] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2a : ckTop 212234976 xR2a.val = true := by
  decide +kernel

-- xR2b: traced 1.44 GB, model compile 3.07 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2b : {v : Nat // v = cstL47 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRb 0 9 27 cs false (Pilot.Q95.wr 3) (fldAt 50145228 162089748 xR2a.val) fun ok F =>
    withChk 100290456 ok (extW 486 9 27 51585 [281933, 197685, 113435, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2b : ckTop 100290456 xR2b.val = true := by
  decide +kernel

-- xR3a: traced 1.73 GB, model compile 4.97 / replay 3.93 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3a : {v : Nat // v = cstL3 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRa 0 9 27 0 cs false false (Pilot.Q95.wr 4) fun ok f2 f3 v24 =>
    recB2 50145228 162089748 (ok && fitW 162089748 [v24]) (extW 486 9 27 51585 [450431, 366182] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3a : ckTop 212234976 xR3a.val = true := by
  decide +kernel

-- xR3b: traced 1.44 GB, model compile 3.07 / replay 2.99 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3b : {v : Nat // v = cstL47 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyRb 0 9 27 cs false (Pilot.Q95.wr 4) (fldAt 50145228 162089748 xR3a.val) fun ok F =>
    withChk 100290456 ok (extW 486 9 27 51585 [281933, 197685, 113435, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3b : ckTop 100290456 xR3b.val = true := by
  decide +kernel

end Pilot.Nd95
