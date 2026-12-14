import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N79G

noncomputable section
namespace Pilot.Nd79
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q79.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q79.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q79.wr 2).P0, (Pilot.Q79.wr 2).W, (Pilot.Q79.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q79.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 2106 39 27 345790 1 false (Pilot.Q79.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (452005*39*27) (foldC 1 39 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (452005*39*27) 39 27 (foldC 1 39 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR2 1 39 27 cs false (Pilot.Q79.wr 2) fun ok f2 =>
    recB2 0 951922530 (ok && fitW 951922530 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 452005 1053 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR2 1 39 27 cs false (Pilot.Q79.wr 2) fun ok f2 =>
    recB2 0 951922530 (ok && fitW 951922530 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 951922530 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 88615722 true (extW 2106 39 27 42073 [409932] [(fldAt 0 951922530 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 88615722 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR3 1 39 27 0 cs true (Pilot.Q79.wr 2) (fldAt 0 951922530 xR1L2.val) fun ok f3 =>
    withChk 88615722 ok (extW 2106 39 27 42073 [333258] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 88615722 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR4 1 39 27 cs (fldAt 0 951922530 xR1L2.val) fun f4 =>
    recB2 88615722 628971642 (true && fitW 628971642 [f4]) (extW 2106 39 27 42073 [256584] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR5 1 39 27 cs false (Pilot.Q79.wr 2) (fldAt 88615722 628971642 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 88615722 306020754 (ok && fitW 306020754 [v4l, f5h]) (extW 2106 39 27 42073 [179911] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR67 1 39 27 cs false (fldAt 0 951922530 xR1L2.val) (fldAt 88615722 306020754 xR1L5.val) (fldAt 394636476 306020754 xR1L5.val) fun f6 f7 =>
    withChk 177231444 true (extW 2106 39 27 42073 [103236, 26563] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 88615722 717587364 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 717587364 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 88615722 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 88615722 700657230 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 700657230 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 88615722 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 39 27 452005 375331 298657 221984 145309 68636 fun cs =>
    bodyR67 1 39 27 cs false (fldAt 0 951922530 xR1L2.val) (fldAt 88615722 306020754 xR1L5.val) (fldAt 394636476 306020754 xR1L5.val) fun f6 f7 =>
    withChk 177231444 true (extW 2106 39 27 42073 [103236, 26563] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 177231444 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 2262 2106 39 29 42073 16 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 2262 2106 39 29 42073 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 2262 2106 39 29 42073 16 1 (fldAt 0 95179110 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 2262 2106 39 29 42073 16 1 (fldAt 0 95179110 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 2262 2106 39 29 42073 16 (Pilot.NodesU.fld (2262*42073 + 256*39) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 2262 2106 39 29 42073 16 (Pilot.NodesU.fld (2262*42073 + 256*39) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 2262 2106 39 29 42073 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 9984
      [Pilot.NodesPK.rec1 2262 39 29 345790 0 true (Pilot.Q79.wr 1).A,
       Pilot.NodesPK.rec1 2106 39 27 345790 1 false (Pilot.Q79.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 2106, S := 96, hs := 39, h := 14, nW := 42073, E1 := 88615722, beta := 67108864, n1 := 345790,
    a0 := 76675, Wb0 := 563281,
    bs := [153349, 230023, 306697, 383370, 460045, 536718],
    cs := [409932, 333258, 256584, 179911, 103236, 26563],
    lay := [(0, 29), (1053, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd79

end
