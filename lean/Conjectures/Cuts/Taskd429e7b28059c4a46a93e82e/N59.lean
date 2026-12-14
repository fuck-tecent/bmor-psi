import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N59G

noncomputable section
namespace Pilot.Nd59
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q59.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q59.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q59.wr 2).P0, (Pilot.Q59.wr 2).W, (Pilot.Q59.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q59.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 1566 29 27 465016 1 false (Pilot.Q59.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (607983*29*27) (foldC 1 29 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (607983*29*27) 29 27 (foldC 1 29 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR2 1 29 27 cs false (Pilot.Q59.wr 2) fun ok f2 =>
    recB2 0 952101378 (ok && fitW 952101378 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 607983 783 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR2 1 29 27 cs false (Pilot.Q59.wr 2) fun ok f2 =>
    recB2 0 952101378 (ok && fitW 952101378 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 952101378 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 88812152 true (extW 1566 29 27 56708 [551275] [(fldAt 0 952101378 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 88812152 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR3 1 29 27 0 cs false (Pilot.Q59.wr 2) (fldAt 0 952101378 xR1L2.val) fun ok f3 =>
    withChk 88812152 ok (extW 1566 29 27 56708 [448163] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 88812152 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR4 1 29 27 cs (fldAt 0 952101378 xR1L2.val) fun f4 =>
    recB2 88812152 629154594 (true && fitW 629154594 [f4]) (extW 1566 29 27 56708 [345051] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR5 1 29 27 cs false (Pilot.Q59.wr 2) (fldAt 88812152 629154594 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 88812152 306207810 (ok && fitW 306207810 [v4l, f5h]) (extW 1566 29 27 56708 [241940] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR67 1 29 27 cs false (fldAt 0 952101378 xR1L2.val) (fldAt 88812152 306207810 xR1L5.val) (fldAt 395019962 306207810 xR1L5.val) fun f6 f7 =>
    withChk 177624304 true (extW 1566 29 27 56708 [138827, 35716] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 88812152 717966746 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 717966746 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 88812152 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 88812152 701227772 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 701227772 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 88812152 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
    bodyR67 1 29 27 cs false (fldAt 0 952101378 xR1L2.val) (fldAt 88812152 306207810 xR1L5.val) (fldAt 395019962 306207810 xR1L5.val) fun f6 f7 =>
    withChk 177624304 true (extW 1566 29 27 56708 [138827, 35716] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 177624304 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 1682 1566 29 29 56708 16 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 1682 1566 29 29 56708 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 1682 1566 29 29 56708 16 1 (fldAt 0 95390280 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 1682 1566 29 29 56708 16 1 (fldAt 0 95390280 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 1682 1566 29 29 56708 16 (Pilot.NodesU.fld (1682*56708 + 256*29) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 1682 1566 29 29 56708 16 (Pilot.NodesU.fld (1682*56708 + 256*29) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 1682 1566 29 29 56708 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 7424
      [Pilot.NodesPK.rec1 1682 29 29 465016 0 true (Pilot.Q59.wr 1).A,
       Pilot.NodesPK.rec1 1566 29 27 465016 1 false (Pilot.Q59.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 1566, S := 96, hs := 29, h := 14, nW := 56708, E1 := 88812152, beta := 67108864, n1 := 465016,
    a0 := 103113, Wb0 := 757500,
    bs := [206225, 309337, 412449, 515560, 618673, 721784],
    cs := [551275, 448163, 345051, 241940, 138827, 35716],
    lay := [(0, 29), (783, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd59

end
