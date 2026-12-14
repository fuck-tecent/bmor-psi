import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd95x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 95 (xC4PF012, xC4PG012V, xC4L2x, xC4L3, xC4L4, xC4L5, xC4L67).

namespace Pilot.Nd95
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xC4PF012: traced 1.42 GB, model compile 3.66 / replay 3.59 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PF012 : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyPF false 0 9 27 cs ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6) fun ok a1 a2 a3 =>
    recB2 0 243979776 (ok && fitW 243979776 [a1, a2, a3]) 0 [a1, a2, a3]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PF012 : ckTop 731939328 xC4PF012.val = true := by
  decide +kernel

-- xC4PG012V: traced 1.88 GB, model compile 3.47 / replay 3.28 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4PG012V : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyPG false 0 9 27 cs ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6) fun ok a1 a2 a3 =>
    combV false cs (xsgOf false 0 ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩)
      (fldAt 0 243979776 xC4PF012.val) (fldAt 243979776 243979776 xC4PF012.val) (fldAt 487959552 243979776 xC4PF012.val) a1 a2 a3 fun vr2 vi2 =>
    recB2 0 243979779 (ok && fitW 243979779 [vr2, vi2]) 0 [vr2, vi2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4PG012V : ckTop 487959558 xC4PG012V.val = true := by
  decide +kernel

-- xC4L2x: traced 1.03 GB, model compile 1.81 / replay 1.81 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L2x : {v : Nat // v = cstL2 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    withChk 50145228 true (extW 486 9 27 51585 [450431, 450431] (bias2 cs [(fldAt 0 243979779 xC4PG012V.val), (fldAt 243979779 243979779 xC4PG012V.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L2x : ckTop 50145228 xC4L2x.val = true := by
  decide +kernel

-- xC4L3: traced 1.71 GB, model compile 3.79 / replay 3.62 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L3 : {v : Nat // v = cstL3 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyC3 false 0 9 27 cs ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6)
      (fldAt 0 243979779 xC4PG012V.val) (fldAt 243979779 243979779 xC4PG012V.val) fun ok re3 im3 =>
    withChk 50145228 ok (extW 486 9 27 51585 [366182, 366182] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L3 : ckTop 50145228 xC4L3.val = true := by
  decide +kernel

-- xC4L4: traced 1.65 GB, model compile 2.62 / replay 2.62 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4 : {v : Nat // v = cstL45 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    chainC4 false 0 9 cs 27 (fldAt 0 243979779 xC4PG012V.val) (fldAt 243979779 243979779 xC4PG012V.val) fun re4 im4 wr4 wi4 =>
    recB2 50145228 162089751 (true && fitW 162089751 [wr4, wi4]) (extW 486 9 27 51585 [281933, 281933] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L4 : ckTop 374324730 xC4L4.val = true := by
  decide +kernel

-- xC4L5: traced 1.46 GB, model compile 3.10 / replay 3.03 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5 : {v : Nat // v = cstL45 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    bodyC5 false 0 9 27 cs ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6)
      (fldAt 50145228 162089751 xC4L4.val) (fldAt 212234979 162089751 xC4L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 50145228 39255192 (ok && fitW 39255192 [r5h, i5h]) (extW 486 9 27 51585 [197685, 197685] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L5 : ckTop 128655612 xC4L5.val = true := by
  decide +kernel

-- xC4L67: traced 1.47 GB, model compile 2.38 / replay 2.38 G
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L67 : {v : Nat // v = cstL67 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
    chainC67 false 0 9 cs 27 (fldAt 0 243979779 xC4PG012V.val) (fldAt 243979779 243979779 xC4PG012V.val)
      (fldAt 50145228 162089751 xC4L4.val) (fldAt 212234979 162089751 xC4L4.val) (fldAt 50145228 39255192 xC4L5.val) (fldAt 89400420 39255192 xC4L5.val) fun F =>
    withChk 100290456 true (extW 486 9 27 51585 [113435, 113435, 29187, 29187] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kC4L67 : ckTop 100290456 xC4L67.val = true := by
  decide +kernel

end Pilot.Nd95
