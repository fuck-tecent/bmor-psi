import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd77
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd77x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 77 (xGa, xGb, xR1a, xR1b, xR2a, xR2b, xR3a, xR3b, xC4C2r, xC4C2i, xC4L2x, xC4L3, xC4L4, xC4L5, xC4L67, xC5C2r, xC5C2i, xC5L2x).

namespace Pilot.Nd77
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

set_option maxRecDepth 8192 in
def kTk : okT 81 29 596142 496095 396048 296002 195954 95908 (Pilot.Q77.wr 0) = true := by
  decide +kernel

-- xGa: traced 0.97 GB, model compile 2.98 / replay 2.40 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGa : {v : Nat // v = cstU 5 29 596143 496097 396051 296006 195959 95914 fun cu =>
    bodyGa 5 29 26 0 cu (Pilot.Q77.wr 1) fun ok f2 f3 f24 =>
    recB2 35530460 114854790 (ok && fitW 114854790 [f24]) (extW 290 5 29 61255 [534888, 434842] [f2, f3]) [f24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGa : ckTop 150385250 xGa.val = true := by
  decide +kernel

-- xGb: traced 0.76 GB, model compile 1.83 / replay 1.79 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGb : {v : Nat // v = cstU 5 29 596143 496097 396051 296006 195959 95914 fun cu =>
    bodyGb 5 29 26 cu (Pilot.Q77.wr 1) (fldAt 35530460 114854790 xGa.val) fun ok F =>
    withChk 71060920 ok (extW 290 5 29 61255 [334796, 234751, 134704, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kGb : ckTop 71060920 xGb.val = true := by
  decide +kernel

-- xR1a: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1a : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRa 0 5 28 0 cs true true (Pilot.Q77.wr 2) fun ok f2 f3 v24 =>
    recB2 34305360 110894280 (ok && fitW 110894280 [v24]) (extW 280 5 28 61255 [534888, 434842] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1a : ckTop 145199640 xR1a.val = true := by
  decide +kernel

-- xR1b: traced 0.99 GB, model compile 2.25 / replay 2.20 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1b : {v : Nat // v = cstL47 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRb 0 5 28 cs false (Pilot.Q77.wr 2) (fldAt 34305360 110894280 xR1a.val) fun ok F =>
    withChk 68610720 ok (extW 280 5 28 61255 [334796, 234751, 134704, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR1b : ckTop 68610720 xR1b.val = true := by
  decide +kernel

-- xR2a: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2a : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRa 0 5 28 0 cs true false (Pilot.Q77.wr 3) fun ok f2 f3 v24 =>
    recB2 34305360 110894280 (ok && fitW 110894280 [v24]) (extW 280 5 28 61255 [534888, 434842] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2a : ckTop 145199640 xR2a.val = true := by
  decide +kernel

-- xR2b: traced 0.99 GB, model compile 2.25 / replay 2.20 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2b : {v : Nat // v = cstL47 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRb 0 5 28 cs false (Pilot.Q77.wr 3) (fldAt 34305360 110894280 xR2a.val) fun ok F =>
    withChk 68610720 ok (extW 280 5 28 61255 [334796, 234751, 134704, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR2b : ckTop 68610720 xR2b.val = true := by
  decide +kernel

-- xR3a: traced 1.19 GB, model compile 3.55 / replay 2.84 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3a : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRa 0 5 28 0 cs true true (Pilot.Q77.wr 4) fun ok f2 f3 v24 =>
    recB2 34305360 110894280 (ok && fitW 110894280 [v24]) (extW 280 5 28 61255 [534888, 434842] [f2, f3]) [v24]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3a : ckTop 145199640 xR3a.val = true := by
  decide +kernel

-- xR3b: traced 0.99 GB, model compile 2.25 / replay 2.20 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3b : {v : Nat // v = cstL47 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyRb 0 5 28 cs true (Pilot.Q77.wr 4) (fldAt 34305360 110894280 xR3a.val) fun ok F =>
    withChk 68610720 ok (extW 280 5 28 61255 [334796, 234751, 134704, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3b : ckTop 68610720 xR3b.val = true := by
  decide +kernel

-- xC4C2r: traced 1.04 GB, model compile 3.59 / replay 2.29 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4C2r : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2r true 0 5 28 cs ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4C2r : ckTop 166920043 xC4C2r.val = true := by
  decide +kernel

-- xC4C2i: traced 1.04 GB, model compile 3.59 / replay 2.29 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4C2i : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2i true 0 5 28 cs ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4C2i : ckTop 166920043 xC4C2i.val = true := by
  decide +kernel

-- xC4L2x: traced 0.70 GB, model compile 1.39 / replay 1.39 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L2x : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    withChk 34305360 true (extW 280 5 28 61255 [534888, 534888] (bias2 cs [(fldAt 0 166920043 xC4C2r.val), (fldAt 0 166920043 xC4C2i.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L2x : ckTop 34305360 xC4L2x.val = true := by
  decide +kernel

-- xC4L3: traced 1.19 GB, model compile 2.78 / replay 2.67 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3 : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC3 true 0 5 28 cs ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6)
      (fldAt 0 166920043 xC4C2r.val) (fldAt 0 166920043 xC4C2i.val) fun ok re3 im3 =>
    withChk 34305360 ok (extW 280 5 28 61255 [434842, 434842] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3 : ckTop 34305360 xC4L3.val = true := by
  decide +kernel

-- xC4L4: traced 1.12 GB, model compile 1.92 / replay 1.92 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC4 true 0 5 cs 28 (fldAt 0 166920043 xC4C2r.val) (fldAt 0 166920043 xC4C2i.val) fun re4 im4 wr4 wi4 =>
    recB2 34305360 110894283 (true && fitW 110894283 [wr4, wi4]) (extW 280 5 28 61255 [334796, 334796] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4 : ckTop 256093926 xC4L4.val = true := by
  decide +kernel

-- xC4L5: traced 0.99 GB, model compile 2.26 / replay 2.21 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC5 true 0 5 28 cs ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6)
      (fldAt 34305360 110894283 xC4L4.val) (fldAt 145199643 110894283 xC4L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 34305360 26855920 (ok && fitW 26855920 [r5h, i5h]) (extW 280 5 28 61255 [234751, 234751] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5 : ckTop 88017200 xC4L5.val = true := by
  decide +kernel

-- xC4L67: traced 1.01 GB, model compile 1.78 / replay 1.78 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L67 : {v : Nat // v = cstL67 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC67 true 0 5 cs 28 (fldAt 0 166920043 xC4C2r.val) (fldAt 0 166920043 xC4C2i.val)
      (fldAt 34305360 110894283 xC4L4.val) (fldAt 145199643 110894283 xC4L4.val) (fldAt 34305360 26855920 xC4L5.val) (fldAt 61161280 26855920 xC4L5.val) fun F =>
    withChk 68610720 true (extW 280 5 28 61255 [134704, 134704, 34659, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L67 : ckTop 68610720 xC4L67.val = true := by
  decide +kernel

-- xC5C2r: traced 1.04 GB, model compile 3.59 / replay 2.29 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5C2r : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2r true 0 5 28 cs ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5C2r : ckTop 166920043 xC5C2r.val = true := by
  decide +kernel

-- xC5C2i: traced 1.04 GB, model compile 3.59 / replay 2.29 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5C2i : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2i true 0 5 28 cs ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5C2i : ckTop 166920043 xC5C2i.val = true := by
  decide +kernel

-- xC5L2x: traced 0.70 GB, model compile 1.39 / replay 1.39 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L2x : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    withChk 34305360 true (extW 280 5 28 61255 [534888, 534888] (bias2 cs [(fldAt 0 166920043 xC5C2r.val), (fldAt 0 166920043 xC5C2i.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC5L2x : ckTop 34305360 xC5L2x.val = true := by
  decide +kernel

end Pilot.Nd77
