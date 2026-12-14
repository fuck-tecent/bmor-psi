import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N103G

noncomputable section
namespace Pilot.Nd103
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q103.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q103.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q103.wr 2).P0, (Pilot.Q103.wr 2).W, (Pilot.Q103.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q103.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 2754 51 27 264422 1 true (Pilot.Q103.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (345579*51*27) (foldC 1 51 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (345579*51*27) 51 27 (foldC 1 51 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR2 1 51 27 cs false (Pilot.Q103.wr 2) fun ok f2 =>
    recB2 0 951724566 (ok && fitW 951724566 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 345579 1377 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR2 1 51 27 cs false (Pilot.Q103.wr 2) fun ok f2 =>
    recB2 0 951724566 (ok && fitW 951724566 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 951724566 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 88441242 true (extW 2754 51 27 32109 [313470] [(fldAt 0 951724566 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 88441242 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR3 1 51 27 0 cs true (Pilot.Q103.wr 2) (fldAt 0 951724566 xR1L2.val) fun ok f3 =>
    withChk 88441242 ok (extW 2754 51 27 32109 [254838] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 88441242 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR4 1 51 27 cs (fldAt 0 951724566 xR1L2.val) fun f4 =>
    recB2 88441242 628779510 (true && fitW 628779510 [f4]) (extW 2754 51 27 32109 [196206] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR5 1 51 27 cs true (Pilot.Q103.wr 2) (fldAt 88441242 628779510 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 88441242 305834454 (ok && fitW 305834454 [v4l, f5h]) (extW 2754 51 27 32109 [137575] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR67 1 51 27 cs true (fldAt 0 951724566 xR1L2.val) (fldAt 88441242 305834454 xR1L5.val) (fldAt 394275696 305834454 xR1L5.val) fun f6 f7 =>
    withChk 176882484 true (extW 2754 51 27 32109 [78942, 20311] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 88441242 717220752 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 717220752 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 88441242 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 88441242 700110150 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 700110150 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 88441242 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
    bodyR67 1 51 27 cs true (fldAt 0 951724566 xR1L2.val) (fldAt 88441242 305834454 xR1L5.val) (fldAt 394275696 305834454 xR1L5.val) fun f6 f7 =>
    withChk 176882484 true (extW 2754 51 27 32109 [78942, 20311] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 176882484 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 3060 2754 51 30 32109 15 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 3060 2754 51 30 32109 15 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 3060 2754 51 30 32109 15 1 (fldAt 0 98266596 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 3060 2754 51 30 32109 15 1 (fldAt 0 98266596 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 3060 2754 51 30 32109 15 (Pilot.NodesU.fld (3060*32109 + 256*51) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 3060 2754 51 30 32109 15 (Pilot.NodesU.fld (3060*32109 + 256*51) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 3060 2754 51 30 32109 15 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 13056
      [Pilot.NodesPK.rec1 3060 51 30 264422 0 true (Pilot.Q103.wr 1).A,
       Pilot.NodesPK.rec1 2754 51 27 264422 1 true (Pilot.Q103.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 2754, S := 96, hs := 51, h := 14, nW := 32109, E1 := 88441242, beta := 67108864, n1 := 264422,
    a0 := 58633, Wb0 := 430735,
    bs := [117265, 175897, 234529, 293160, 351793, 410424],
    cs := [313470, 254838, 196206, 137575, 78942, 20311],
    lay := [(0, 30), (1377, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd103

end
