import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word83
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S83

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw83
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 73354 2337 27 220064
    (hsOf Pilot.Q83.rs) Pilot.S83.l83)} := ⟨_, rfl⟩

end Pilot.Fw83

namespace Pilot.Q83
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw83

noncomputable def o83 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 330812 202652 0 fT.val,
    Words9.kind 27 330812 202652 1 fT.val,
    Words9.kind 27 330812 202652 2 fT.val,
    Words9.kind 27 330812 202652 3 fT.val,
    Words9.kind 27 330812 202652 4 fT.val⟩,
   ⟨wordB 41 30 9 330812 202652 2 2 0 0 true [f0.val],
    wordB 41 30 9 330812 202652 2 2 1 0 true [f0.val],
    wordB 41 30 9 330812 202652 2 2 2 0 true [f0.val],
    wordB 41 30 9 330812 202652 2 2 3 0 true [f0.val],
    wordB 41 30 9 330812 202652 2 2 4 0 true [f0.val]⟩,
   ⟨wordB 41 27 9 330812 202652 2 2 0 1 true [f1.val],
    wordB 41 27 9 330812 202652 2 2 1 1 false [f1.val],
    wordB 41 27 9 330812 202652 2 2 2 1 true [f1.val],
    wordB 41 27 9 330812 202652 2 2 3 1 true [f1.val],
    wordB 41 27 9 330812 202652 2 2 4 1 false [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o83.getD i wz

end Pilot.Q83

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p83 : Pilot.NodesPK.ParamsP :=
  { q := 83, R := 19503, M := 1400040, a0 := 73354, n := 330812, n1 := 330812, hs := 41, t := PrimeAP.Cyclic.tab 83,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40],
    lb := [2460, 2214], w := [30, 27],
    m := [435625, 362272, 288919, 215567, 142213, 68861],
    bs := [146707, 220060, 293413, 366765, 440119, 513471],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
       bodyGT 41 30 25 81 30 435624 362270 288916 215563 142208 68855 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 41 27 435625 362272 288919 215567 142213 68861 fun cs =>
       bodyR 1 41 27 cs true
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs false true F)] }

end Pilot.Check95

namespace Pilot.Nd83
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 30 435624 362270 288916 215563 142208 68855 (Pilot.Q83.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q83.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q83.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q83.wr 1).P0, (Pilot.Q83.wr 1).W, (Pilot.Q83.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q83.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 2460 41 30 330812 0 true (Pilot.Q83.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (435625*41*30) (cm 41 30) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (435625*41*30) 41 30 (cm 41 30) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG2 41 30 25 cu (Pilot.Q83.wr 1) fun ok f2 =>
    recB2 0 1071637500 (ok && fitW 1071637500 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 435625 1230 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG2 41 30 25 cu (Pilot.Q83.wr 1) fun ok f2 =>
    recB2 0 1071637500 (ok && fitW 1071637500 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 106895036 true (extW 2460 41 30 43449 [392176] [(fldAt 0 1071637500 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG3 41 30 25 0 cu (Pilot.Q83.wr 1) (fldAt 0 1071637500 xGL2.val) fun ok f3 =>
    withChk 106895036 ok (extW 2460 41 30 43449 [318823] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG4 41 30 25 cu (fldAt 0 1071637500 xGL2.val) fun ok f4 =>
    recB2 106895036 710740740 (ok && fitW 710740740 [f4]) (extW 2460 41 30 43449 [245470] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG5 41 30 25 cu (Pilot.Q83.wr 1) (fldAt 106895036 710740740 xGL4.val) fun ok f5 f4h f5h =>
    recB2 106895036 349843980 (ok && fitW 349843980 [f4h, f5h]) (extW 2460 41 30 43449 [172118] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG67 41 30 25 cu (fldAt 0 1071637500 xGL2.val) (fldAt 106895036 349843980 xGL5.val) (fldAt 456739016 349843980 xGL5.val) fun ok f6 f7 =>
    withChk 213790072 ok (extW 2460 41 30 43449 [98764, 25412] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1071637500 xGL2.val
    (PrimeAP.RecordPair.store 106895036 106895036 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1071637500 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 106895036 106895036 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 106895036 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 106895036 true (extW 2460 41 30 43449 [392176] [(fldAt 0 1071637500 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 106895036 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG3 41 30 25 0 cu (Pilot.Q83.wr 1) (fldAt 0 1071637500 xGL2.val) fun ok f3 =>
    withChk 106895036 ok (extW 2460 41 30 43449 [318823] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 106895036 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 106895036 817635776 xGL4.val
    (PrimeAP.RecordPair.store 106895036 806582996 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 817635776 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 106895036 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 106895036 806582996 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 806582996 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 106895036 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 41 30 435625 362272 288919 215567 142213 68861 fun cu =>
    bodyG67 41 30 25 cu (fldAt 0 1071637500 xGL2.val) (fldAt 106895036 349843980 xGL5.val) (fldAt 456739016 349843980 xGL5.val) fun ok f6 f7 =>
    withChk 213790072 ok (extW 2460 41 30 43449 [98764, 25412] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 213790072 xGL67.val = true := by decide +kernel

end Pilot.Nd83
end
