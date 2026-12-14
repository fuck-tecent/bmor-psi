import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x3
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd81x4 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 81 (xC3L2x, xC3L3m, xC3L3mx, xC3L3rs, xC3L3is, xC3L4r, xC3L4i, xC3L5r, xC3L5i, xC3L67).

namespace Pilot.Nd81
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC3L2x: traced 1.58 GB, model compile 2.53 / replay 2.53 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L2x : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    withChk 74764044 true (extW 486 9 27 76913 [671625, 671625] (bias2 cs [(fldAt 0 363789471 xC3PG01Vr.val), (fldAt 0 363789471 xC3PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L2x : ckTop 74764044 xC3L2x.val = true := by
  decide +kernel

-- xC3L3m: traced 0.89 GB, model compile 2.46 / replay 2.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3m : {v : Nat // v = bodyC3m true 2 9 27 ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok Mr Mi _ =>
    recB2 0 275336496 (ok && fitW 275336496 [Mr, Mi]) 0 [Mr, Mi]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3m : ckTop 550672992 xC3L3m.val = true := by
  decide +kernel

-- xC3L3mx: traced 0.61 GB, model compile 1.84 / replay 1.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3mx : {v : Nat // v = bodyC3m true 2 9 27 ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6) fun ok _ _ Mx =>
    recB2 0 275336496 (ok && fitW 275336496 [Mx]) 0 [Mx]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3mx : ckTop 275336496 xC3L3mx.val = true := by
  decide +kernel

-- xC3L3rs: traced 1.86 GB, model compile 2.89 / replay 2.89 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3rs : {v : Nat // v = cstL3c 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC3s false true 2 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩ (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) (fldAt 0 275336496 xC3L3m.val) (fldAt 275336496 275336496 xC3L3m.val) (fldAt 0 275336496 xC3L3mx.val) fun v =>
    withChk 37382022 true (extW 486 9 27 76913 [546002] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3rs : ckTop 37382022 xC3L3rs.val = true := by
  decide +kernel

-- xC3L3is: traced 2.00 GB, model compile 3.07 / replay 3.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L3is : {v : Nat // v = cstL3c 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC3s true true 2 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩ (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) (fldAt 0 275336496 xC3L3m.val) (fldAt 275336496 275336496 xC3L3m.val) (fldAt 0 275336496 xC3L3mx.val) fun v =>
    withChk 37382022 true (extW 486 9 27 76913 [546002] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L3is : ckTop 37382022 xC3L3is.val = true := by
  decide +kernel

-- xC3L4r: traced 2.07 GB, model compile 3.16 / replay 3.16 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4r : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC4c false true 2 9 cs 27 (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) fun v =>
    recB2 37382022 241683915 (true && fitW 241683915 [v]) (extW 486 9 27 76913 [420379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4r : ckTop 279065937 xC3L4r.val = true := by
  decide +kernel

-- xC3L4i: traced 2.13 GB, model compile 3.24 / replay 3.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4i : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC4c true true 2 9 cs 27 (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) fun v =>
    recB2 37382022 241683915 (true && fitW 241683915 [v]) (extW 486 9 27 76913 [420379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L4i : ckTop 279065937 xC3L4i.val = true := by
  decide +kernel

-- xC3L5r: traced 1.93 GB, model compile 3.95 / replay 3.85 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5r : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC5c false true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6)
      (fldAt 37382022 241683915 xC3L4r.val) (fldAt 37382022 241683915 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 37382022 58526064 (ok && fitW 58526064 [vh]) (extW 486 9 27 76913 [294757] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5r : ckTop 95908086 xC3L5r.val = true := by
  decide +kernel

-- xC3L5i: traced 2.02 GB, model compile 4.11 / replay 4.01 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5i : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC5c true true 2 9 27 cs ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false⟩
      (Pilot.Q81.wr 5) (Pilot.Q81.wr 6)
      (fldAt 37382022 241683915 xC3L4r.val) (fldAt 37382022 241683915 xC3L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 37382022 58526064 (ok && fitW 58526064 [vh]) (extW 486 9 27 76913 [294757] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L5i : ckTop 95908086 xC3L5i.val = true := by
  decide +kernel

-- xC3L67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L67 : {v : Nat // v = cstL47 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC6 true 2 9 cs 27 (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) (fldAt 37382022 241683915 xC3L4r.val) (fldAt 37382022 241683915 xC3L4i.val) fun re6 im6 =>
    chainC7 true 2 9 cs 27 (fldAt 0 363789471 xC3PG01Vr.val) (fldAt 0 363789471 xC3PG2Vi.val) (fldAt 37382022 58526064 xC3L5r.val) (fldAt 37382022 58526064 xC3L5i.val) fun re7 im7 =>
    withChk 149528088 true (extW 486 9 27 76913 [169133, 169133, 43511, 43511] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC3L67 : ckTop 149528088 xC3L67.val = true := by
  decide +kernel

end Pilot.Nd81
