import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd75x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 75 (xR3L67, xC4PF012, xC4PG012V, xC4L2x, xC4L3r, xC4L3i, xC4L4r, xC4L4i, xC4L5r, xC4L5i, xC4L67).

namespace Pilot.Nd75
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xR3L67: traced 0.85 GB, model compile 2.01 / replay 1.96 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L67 : {v : Nat // v = cstL67 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyR67 0 5 27 cs true (fldAt 26176700 254749320 xR3L2.val) (fldAt 52353400 83736720 xR3L45.val) (fldAt 136090120 83736720 xR3L45.val) fun f6 f7 =>
    withChk 52353400 true (extW 270 5 27 96946 [213190, 54846] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kR3L67 : ckTop 52353400 xR3L67.val = true := by
  decide +kernel

-- xC4PF012: traced 1.48 GB, model compile 3.80 / replay 3.73 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PF012 : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyPF false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6) fun ok a1 a2 a3 =>
    recB2 0 254749320 (ok && fitW 254749320 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PF012 : ckTop 764247960 xC4PF012.val = true := by
  decide +kernel

-- xC4PG012V: traced 1.96 GB, model compile 3.60 / replay 3.41 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PG012V : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyPG false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 254749320 xC4PF012.val) (fldAt 254749320 254749320 xC4PF012.val) (fldAt 509498640 254749320 xC4PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 254749323 (ok && fitW 254749323 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PG012V : ckTop 509498646 xC4PG012V.val = true := by
  decide +kernel

-- xC4L2x: traced 1.11 GB, model compile 1.91 / replay 1.91 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L2x : {v : Nat // v = cstL2 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    withChk 52353400 true (extW 270 5 27 96946 [846570, 846570] (bias2 cs [(fldAt 0 254749323 xC4PG012V.val), (fldAt 254749323 254749323 xC4PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L2x : ckTop 52353400 xC4L2x.val = true := by
  decide +kernel

-- xC4L3r: traced 1.42 GB, model compile 3.24 / replay 3.09 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3r : {v : Nat // v = cstL3c 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC3c false false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6)
      (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) fun ok v =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3r : ckTop 26176700 xC4L3r.val = true := by
  decide +kernel

-- xC4L3i: traced 1.62 GB, model compile 3.63 / replay 3.47 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3i : {v : Nat // v = cstL3c 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC3c true false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6)
      (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) fun ok v =>
    withChk 26176700 ok (extW 270 5 27 96946 [688225] [v])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3i : ckTop 26176700 xC4L3i.val = true := by
  decide +kernel

-- xC4L4r: traced 1.28 GB, model compile 2.13 / replay 2.13 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4r : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC4c false false 0 5 cs 27 (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) fun v =>
    recB2 26176700 169243023 (true && fitW 169243023 [v]) (extW 270 5 27 96946 [529880] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4r : ckTop 195419723 xC4L4r.val = true := by
  decide +kernel

-- xC4L4i: traced 1.45 GB, model compile 2.35 / replay 2.35 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4i : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC4c true false 0 5 cs 27 (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) fun v =>
    recB2 26176700 169243023 (true && fitW 169243023 [v]) (extW 270 5 27 96946 [529880] [v]) [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4i : ckTop 195419723 xC4L4i.val = true := by
  decide +kernel

-- xC4L5r: traced 1.21 GB, model compile 2.65 / replay 2.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5r : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC5c false false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6)
      (fldAt 26176700 169243023 xC4L4r.val) (fldAt 26176700 169243023 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26176700 40983840 (ok && fitW 40983840 [vh]) (extW 270 5 27 96946 [371536] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5r : ckTop 67160540 xC4L5r.val = true := by
  decide +kernel

-- xC4L5i: traced 1.39 GB, model compile 2.97 / replay 2.90 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5i : {v : Nat // v = cstL45 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    bodyC5c true false 0 5 27 cs ⟨true, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q75.wr 5) (Pilot.Q75.wr 6)
      (fldAt 26176700 169243023 xC4L4r.val) (fldAt 26176700 169243023 xC4L4i.val) fun ok v =>
    natStrict (v &&& cs.mh7) fun vh =>
    recB2 26176700 40983840 (ok && fitW 40983840 [vh]) (extW 270 5 27 96946 [371536] [v]) [vh]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5i : ckTop 67160540 xC4L5i.val = true := by
  decide +kernel

-- xC4L67: traced 1.91 GB, model compile 2.95 / replay 2.95 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L67 : {v : Nat // v = cstL47 5 27 943516 785171 626826 468482 310136 151792 fun cs =>
    chainC6 false 0 5 cs 27 (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) (fldAt 26176700 169243023 xC4L4r.val) (fldAt 26176700 169243023 xC4L4i.val) fun re6 im6 =>
    chainC7 false 0 5 cs 27 (fldAt 0 254749323 xC4PG012V.val) (fldAt 254749323 254749323 xC4PG012V.val) (fldAt 26176700 40983840 xC4L5r.val) (fldAt 26176700 40983840 xC4L5i.val) fun re7 im7 =>
    withChk 104706800 true (extW 270 5 27 96946 [213190, 213190, 54846, 54846] [re6, im6, re7, im7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L67 : ckTop 104706800 xC4L67.val = true := by
  decide +kernel

end Pilot.Nd75
