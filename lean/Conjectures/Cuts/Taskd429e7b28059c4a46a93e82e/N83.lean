import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.N83G

noncomputable section
namespace Pilot.Nd83
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

noncomputable def wRA : {v : Nat // v = (Pilot.Q83.wr 2).A} := ⟨_, rfl⟩

noncomputable def wRAm : {v : Nat // v = (Pilot.Q83.wr 2).Am} := ⟨_, rfl⟩

noncomputable def wR : Pilot.Check95.WR := ⟨(Pilot.Q83.wr 2).P0, (Pilot.Q83.wr 2).W, (Pilot.Q83.wr 2).R1, wRA.val, wRAm.val⟩
theorem wR_eq : wR = Pilot.Q83.wr 2 := by
  unfold wR
  rw [wRA.property, wRAm.property]

noncomputable def x1aR : {v : Nat // v = Pilot.NodesPK.rec1 2214 41 27 330812 1 true (Pilot.Q83.wr 2).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wR_eq]; whnf

noncomputable def wRU : {v : Nat // v = PrimeAP.Frugal.fstProd (435625*41*27) (foldC 1 41 27) wR} := ⟨_, rfl⟩

noncomputable def wRV : {v : Nat // v = PrimeAP.Frugal.sndProd (435625*41*27) 41 27 (foldC 1 41 27) wR} := ⟨_, rfl⟩
noncomputable def originalR2 : {v : Nat // v = cstL2 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR2 1 41 27 cs true (Pilot.Q83.wr 2) fun ok f2 =>
    recB2 0 964473750 (ok && fitW 964473750 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR2]; rw [PrimeAP.LazyMask.useL2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def holdR2 : {v : Nat // v = PrimeAP.Half.pack 435625 1107 originalR2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xR1L2 : {v : Nat // v = cstL2 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR2 1 41 27 cs true (Pilot.Q83.wr 2) fun ok f2 =>
    recB2 0 964473750 (ok && fitW 964473750 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdR2.property).trans originalR2.property⟩

theorem kR1L2 : ckTop 964473750 xR1L2.val = true := by decide +kernel

noncomputable def xR1L2x : {v : Nat // v = withChk 96206582 true (extW 2214 41 27 43449 [392176] [(fldAt 0 964473750 xR1L2.val)])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L2x : ckTop 96206582 xR1L2x.val = true := by decide +kernel

noncomputable def xR1L3 : {v : Nat // v = cstL3r 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR3 1 41 27 0 cs false (Pilot.Q83.wr 2) (fldAt 0 964473750 xR1L2.val) fun ok f3 =>
    withChk 96206582 ok (extW 2214 41 27 43449 [318823] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 7; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR3, PrimeAP.LazyMask.useL3r]; whnf

theorem kR1L3 : ckTop 96206582 xR1L3.val = true := by decide +kernel

noncomputable def xR1L4 : {v : Nat // v = cstL45 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR4 1 41 27 cs (fldAt 0 964473750 xR1L2.val) fun f4 =>
    recB2 96206582 639666666 (true && fitW 639666666 [f4]) (extW 2214 41 27 43449 [245470] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useR4, PrimeAP.LazyMask.useL45]

noncomputable def xR1L5 : {v : Nat // v = cstL45 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR5 1 41 27 cs true (Pilot.Q83.wr 2) (fldAt 96206582 639666666 xR1L4.val) fun ok f5 v4l f5h =>
    recB2 96206582 314859582 (ok && fitW 314859582 [v4l, f5h]) (extW 2214 41 27 43449 [172118] [f5]) [v4l, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wR_eq]); rw [PrimeAP.ShortMul.useR5, PrimeAP.LazyMask.useL45]

noncomputable def originalR67 : {v : Nat // v = cstL67 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR67 1 41 27 cs true (fldAt 0 964473750 xR1L2.val) (fldAt 96206582 314859582 xR1L5.val) (fldAt 411066164 314859582 xR1L5.val) fun f6 f7 =>
    withChk 192413164 true (extW 2214 41 27 43449 [98764, 25412] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useL67]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR4 : {v : Nat // v = PrimeAP.RecordPair.store 96206582 735873248 xR1L4.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L4 : ckTop 735873248 xR1L4.val = true :=
  PrimeAP.RecordPair.pass reportR4.property (by decide +kernel)

noncomputable def xR1L4v : {v : Nat // v = fldAt 0 96206582 xR1L4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR4.property⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
noncomputable def reportR5 : {v : Nat // v = PrimeAP.RecordPair.store 96206582 725925746 xR1L5.val originalR67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kR1L5 : ckTop 725925746 xR1L5.val = true :=
  PrimeAP.RecordPair.pass reportR5.property (by decide +kernel)

noncomputable def xR1L5v : {v : Nat // v = fldAt 0 96206582 xR1L5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportR5.property⟩

noncomputable def xR1L67 : {v : Nat // v = cstL67 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
    bodyR67 1 41 27 cs true (fldAt 0 964473750 xR1L2.val) (fldAt 96206582 314859582 xR1L5.val) (fldAt 411066164 314859582 xR1L5.val) fun f6 f7 =>
    withChk 192413164 true (extW 2214 41 27 43449 [98764, 25412] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportR5.property).trans originalR67.property⟩

theorem kR1L67 : ckTop 192413164 xR1L67.val = true := by decide +kernel

noncomputable def xGrL2x : {v : Nat // v = Pilot.NodesPK.reGs 2460 2214 41 30 43449 16 1 xGL2x.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 2460 2214 41 30 43449 16 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL4 : {v : Nat // v = Pilot.NodesPK.reGs 2460 2214 41 30 43449 16 1 (fldAt 0 106895036 xGL4.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL4v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL5 : {v : Nat // v = Pilot.NodesPK.reGs 2460 2214 41 30 43449 16 1 (fldAt 0 106895036 xGL5.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← xGL5v.property, PrimeAP.Compact.useGs]; whnf

noncomputable def xGrL670 : {v : Nat // v = PrimeAP.Compact.fastG 2460 2214 41 30 43449 16 (Pilot.NodesU.fld (2460*43449 + 256*41) 0 xGL67.val)} := ⟨_, rfl⟩

noncomputable def xGrL671 : {v : Nat // v = PrimeAP.Compact.fastG 2460 2214 41 30 43449 16 (Pilot.NodesU.fld (2460*43449 + 256*41) 1 xGL67.val)} := ⟨_, rfl⟩
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 2460 2214 41 30 43449 16 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.Frugal.gs xGrL670.property xGrL671.property]; whnf

noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 10496
      [Pilot.NodesPK.rec1 2460 41 30 330812 0 true (Pilot.Q83.wr 1).A,
       Pilot.NodesPK.rec1 2214 41 27 330812 1 true (Pilot.Q83.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← x1aG.property, ← x1aR.property]; whnf

noncomputable def XsP : List Nat := [xGrL2x.val, xGrL3.val, xGrL4.val, xGrL5.val, xGrL67.val,
  xR1L2x.val, xR1L3.val, xR1L4v.val, xR1L5v.val, xR1L67.val]
noncomputable def R1P : List Nat := [x1a.val]

noncomputable def pP : Pilot.NodesPK.PlanP :=
  { L := 2214, S := 96, hs := 41, h := 14, nW := 43449, E1 := 96206582, beta := 67108864, n1 := 330812,
    a0 := 73354, Wb0 := 538883,
    bs := [146707, 220060, 293413, 366765, 440119, 513471],
    cs := [392176, 318823, 245470, 172118, 98764, 25412],
    lay := [(0, 30), (1107, 27)],
    src := [[(0, 0), (5, 0)], [(1, 0), (6, 0)], [(2, 0), (7, 0)], [(3, 0), (8, 0)], [(4, 0), (9, 0)], [(4, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1)] }

end Pilot.Nd83

end
