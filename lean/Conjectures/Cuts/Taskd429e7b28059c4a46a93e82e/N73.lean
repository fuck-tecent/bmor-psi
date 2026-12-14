import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N73G

noncomputable section
namespace Pilot.Nd73
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q73.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q73.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q73.wr 2).P0, (Pilot.Q73.wr 2).W, (Pilot.Q73.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q73.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 1944 36 27 374608 1 false (Pilot.Q73.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (489707*36*27) (foldC 1 36 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (489707*36*27) 36 27 (foldC 1 36 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR2 1 36 27 cs false (Pilot.Q73.wr 2) fun ok f2 =>
    recB2 0 951990408 (ok && fitW 951990408 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 489707 972 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR2 1 36 27 cs false (Pilot.Q73.wr 2) fun ok f2 =>
    recB2 0 951990408 (ok && fitW 951990408 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 951990408 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 88677000 true (extW 1944 36 27 45611 [444096] [(fldAt 0 951990408 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 88677000 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR3 1 36 27 0 cs false (Pilot.Q73.wr 2) (fldAt 0 951990408 xR1L2.val) fun ok f3 =>
    withChk 88677000 ok (extW 1944 36 27 45611 [361031] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 88677000 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR4 1 36 27 cs (fldAt 0 951990408 xR1L2.val) fun f4 =>
    recB2 88677000 629033688 (true && fitW 629033688 [f4]) (extW 1944 36 27 45611 [277966] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR5 1 36 27 cs false (Pilot.Q73.wr 2) (fldAt 88677000 629033688 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 88677000 306076968 (ok && fitW 306076968 [v4l, f5h]) (extW 1944 36 27 45611 [194902] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR67 1 36 27 cs false (fldAt 0 951990408 xR1L2.val) (fldAt 88677000 306076968 xR1L5.val) (fldAt 394753968 306076968 xR1L5.val) fun f6 f7 =>
    withChk 177354000 true (extW 1944 36 27 45611 [111836, 28772] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 88677000 717710688 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 717710688 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 88677000 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 88677000 700830936 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 700830936 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 88677000 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
    bodyR67 1 36 27 cs false (fldAt 0 951990408 xR1L2.val) (fldAt 88677000 306076968 xR1L5.val) (fldAt 394753968 306076968 xR1L5.val) fun f6 f7 =>
    withChk 177354000 true (extW 1944 36 27 45611 [111836, 28772] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 177354000 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 2088 1944 36 29 45611 16 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 2088 1944 36 29 45611 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 2088 1944 36 29 45611 16 1 (fldAt 0 95244984 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 2088 1944 36 29 45611 16 1 (fldAt 0 95244984 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 2088 1944 36 29 45611 16 (Pilot.NodesU.fld (2088*45611 + 256*36) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 2088 1944 36 29 45611 16 (Pilot.NodesU.fld (2088*45611 + 256*36) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 2088 1944 36 29 45611 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 9216
      [Pilot.NodesPK.rec1 2088 36 29 374608 0 true (Pilot.Q73.wr 1).A,
       Pilot.NodesPK.rec1 1944 36 27 374608 1 false (Pilot.Q73.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 1944, S := 96, hs := 36, h := 14, nW := 45611, E1 := 88677000, beta := 67108864, n1 := 374608,
    a0 := 83066, Wb0 := 610227,
    bs := [166131, 249196, 332261, 415325, 498391, 581455],
    cs := [444096, 361031, 277966, 194902, 111836, 28772],
    lay := [(0, 29), (972, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd73

end
