import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N71G

noncomputable section
namespace Pilot.Nd71
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q71.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q71.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q71.wr 2).P0, (Pilot.Q71.wr 2).W, (Pilot.Q71.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q71.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 1890 35 27 385294 1 true (Pilot.Q71.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (503689*35*27) (foldC 1 35 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (503689*35*27) 35 27 (foldC 1 35 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR2 1 35 27 cs false (Pilot.Q71.wr 2) fun ok f2 =>
    recB2 0 951972210 (ok && fitW 951972210 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 503689 945 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR2 1 35 27 cs false (Pilot.Q71.wr 2) fun ok f2 =>
    recB2 0 951972210 (ok && fitW 951972210 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 951972210 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 88695320 true (extW 1890 35 27 46924 [456765] [(fldAt 0 951972210 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 88695320 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR3 1 35 27 0 cs false (Pilot.Q71.wr 2) (fldAt 0 951972210 xR1L2.val) fun ok f3 =>
    withChk 88695320 ok (extW 1890 35 27 46924 [371331] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 88695320 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR4 1 35 27 cs (fldAt 0 951972210 xR1L2.val) fun f4 =>
    recB2 88695320 629031690 (true && fitW 629031690 [f4]) (extW 1890 35 27 46924 [285897] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR5 1 35 27 cs true (Pilot.Q71.wr 2) (fldAt 88695320 629031690 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 88695320 306091170 (ok && fitW 306091170 [v4l, f5h]) (extW 1890 35 27 46924 [200464] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR67 1 35 27 cs true (fldAt 0 951972210 xR1L2.val) (fldAt 88695320 306091170 xR1L5.val) (fldAt 394786490 306091170 xR1L5.val) fun f6 f7 =>
    withChk 177390640 true (extW 1890 35 27 46924 [115029, 29596] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 88695320 717727010 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 717727010 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 88695320 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 88695320 700877660 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 700877660 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 88695320 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
    bodyR67 1 35 27 cs true (fldAt 0 951972210 xR1L2.val) (fldAt 88695320 306091170 xR1L5.val) (fldAt 394786490 306091170 xR1L5.val) fun f6 f7 =>
    withChk 177390640 true (extW 1890 35 27 46924 [115029, 29596] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 177390640 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 2030 1890 35 29 46924 16 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 2030 1890 35 29 46924 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 2030 1890 35 29 46924 16 1 (fldAt 0 95264680 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 2030 1890 35 29 46924 16 1 (fldAt 0 95264680 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 2030 1890 35 29 46924 16 (Pilot.NodesU.fld (2030*46924 + 256*35) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 2030 1890 35 29 46924 16 (Pilot.NodesU.fld (2030*46924 + 256*35) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 2030 1890 35 29 46924 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 8960
      [Pilot.NodesPK.rec1 2030 35 29 385294 0 true (Pilot.Q71.wr 1).A,
       Pilot.NodesPK.rec1 1890 35 27 385294 1 true (Pilot.Q71.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 1890, S := 96, hs := 35, h := 14, nW := 46924, E1 := 88695320, beta := 67108864, n1 := 385294,
    a0 := 85435, Wb0 := 627634,
    bs := [170869, 256303, 341737, 427170, 512605, 598038],
    cs := [456765, 371331, 285897, 200464, 115029, 29596],
    lay := [(0, 29), (945, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd71

end
