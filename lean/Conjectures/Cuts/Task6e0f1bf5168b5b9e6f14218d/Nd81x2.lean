import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd81x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 81 (xC2L2x, xC2L3m, xC2L3mx, xC2L3rs, xC2L3is, xC2L4r, xC2L4i, xC2L5r, xC2L5i, xC2L67).

namespace Pilot.Nd81
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC2L2x: traced 1.58 GB, model compile 2.53 / replay 2.53 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L2x : {v : Nat // v = cstL2 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    withChk 74764044 true (extW 486 9 27 76913 [671625, 671625] (bias2 cs [(fldAt 0 363789471 xC2PG01Vr.val), (fldAt 0 363789471 xC2PG2Vi.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L2x : ckTop 74764044 xC2L2x.val = true := by
  decide +kernel

-- xC2L3m: traced 0.89 GB, model compile 2.46 / replay 2.42 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3m : {v : Nat // v = bodyC3m true 2 9 27 ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩
      (Pilot.Q81.wr 3) (Pilot.Q81.wr 4) fun ok Mr Mi _ =>
    recB2 0 275336496 (ok && fitW 275336496 [Mr, Mi]) 0 [Mr, Mi]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3m : ckTop 550672992 xC2L3m.val = true := by
  decide +kernel

-- xC2L3mx: traced 0.61 GB, model compile 1.84 / replay 1.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3mx : {v : Nat // v = bodyC3m true 2 9 27 ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩
      (Pilot.Q81.wr 3) (Pilot.Q81.wr 4) fun ok _ _ Mx =>
    recB2 0 275336496 (ok && fitW 275336496 [Mx]) 0 [Mx]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3mx : ckTop 275336496 xC2L3mx.val = true := by
  decide +kernel

-- xC2L3rs: traced 1.86 GB, model compile 2.89 / replay 2.89 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3rs : {v : Nat // v = cstL3c 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC3s false true 2 cs ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩ (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) (fldAt 0 275336496 xC2L3m.val) (fldAt 275336496 275336496 xC2L3m.val) (fldAt 0 275336496 xC2L3mx.val) fun v =>
    withChk 37382022 true (extW 486 9 27 76913 [546002] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3rs : ckTop 37382022 xC2L3rs.val = true := by
  decide +kernel

-- xC2L3is: traced 2.00 GB, model compile 3.07 / replay 3.07 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L3is : {v : Nat // v = cstL3c 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC3s true true 2 cs ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩ (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) (fldAt 0 275336496 xC2L3m.val) (fldAt 275336496 275336496 xC2L3m.val) (fldAt 0 275336496 xC2L3mx.val) fun v =>
    withChk 37382022 true (extW 486 9 27 76913 [546002] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L3is : ckTop 37382022 xC2L3is.val = true := by
  decide +kernel

-- xC2L4r: traced 2.07 GB, model compile 3.16 / replay 3.16 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4r : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC4c false true 2 9 cs 27 (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) fun v =>
    recB2 37382022 241683915 (true && fitW 241683915 [v]) (extW 486 9 27 76913 [420379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4r : ckTop 279065937 xC2L4r.val = true := by
  decide +kernel

-- xC2L4i: traced 2.13 GB, model compile 3.24 / replay 3.24 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4i : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC4c true true 2 9 cs 27 (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) fun v =>
    recB2 37382022 241683915 (true && fitW 241683915 [v]) (extW 486 9 27 76913 [420379] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L4i : ckTop 279065937 xC2L4i.val = true := by
  decide +kernel

-- xC2L5r: traced 1.93 GB, model compile 3.95 / replay 3.85 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5r : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC5c false true 2 9 27 cs ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩
      (Pilot.Q81.wr 3) (Pilot.Q81.wr 4)
      (fldAt 37382022 241683915 xC2L4r.val) (fldAt 37382022 241683915 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 37382022 58526064 (ok && fitW 58526064 [vh]) (extW 486 9 27 76913 [294757] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5r : ckTop 95908086 xC2L5r.val = true := by
  decide +kernel

-- xC2L5i: traced 2.02 GB, model compile 4.11 / replay 4.01 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5i : {v : Nat // v = cstL45 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    bodyC5c true true 2 9 27 cs ⟨true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, false, true⟩
      (Pilot.Q81.wr 3) (Pilot.Q81.wr 4)
      (fldAt 37382022 241683915 xC2L4r.val) (fldAt 37382022 241683915 xC2L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 37382022 58526064 (ok && fitW 58526064 [vh]) (extW 486 9 27 76913 [294757] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L5i : ckTop 95908086 xC2L5i.val = true := by
  decide +kernel

-- xC2L67
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L67 : {v : Nat // v = cstL47 9 27 748538 622915 497292 371670 246046 120424 fun cs =>
    chainC6 true 2 9 cs 27 (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) (fldAt 37382022 241683915 xC2L4r.val) (fldAt 37382022 241683915 xC2L4i.val) fun re6 im6 =>
    chainC7 true 2 9 cs 27 (fldAt 0 363789471 xC2PG01Vr.val) (fldAt 0 363789471 xC2PG2Vi.val) (fldAt 37382022 58526064 xC2L5r.val) (fldAt 37382022 58526064 xC2L5i.val) fun re7 im7 =>
    withChk 149528088 true (extW 486 9 27 76913 [169133, 169133, 43511, 43511] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC2L67 : ckTop 149528088 xC2L67.val = true := by
  decide +kernel

end Pilot.Nd81
