import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word103
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S103

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw103
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 58633 2907 27 175900
    (hsOf Pilot.Q103.rs) Pilot.S103.l103)} := ⟨_, rfl⟩

end Pilot.Fw103

namespace Pilot.Q103
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw103

noncomputable def o103 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 264422 161982 0 fT.val,
    Words9.kind 27 264422 161982 1 fT.val,
    Words9.kind 27 264422 161982 2 fT.val,
    Words9.kind 27 264422 161982 3 fT.val,
    Words9.kind 27 264422 161982 4 fT.val⟩,
   ⟨wordB 51 30 9 264422 161982 1 2 0 0 true [f0.val],
    wordB 51 30 9 264422 161982 1 2 1 0 true [f0.val],
    wordB 51 30 9 264422 161982 1 2 2 0 true [f0.val],
    wordB 51 30 9 264422 161982 1 2 3 0 true [f0.val],
    wordB 51 30 9 264422 161982 1 2 4 0 true [f0.val]⟩,
   ⟨wordB 51 27 9 264422 161982 1 2 0 1 true [f1.val],
    wordB 51 27 9 264422 161982 1 2 1 1 true [f1.val],
    wordB 51 27 9 264422 161982 1 2 2 1 true [f1.val],
    wordB 51 27 9 264422 161982 1 2 3 1 true [f1.val],
    wordB 51 27 9 264422 161982 1 2 4 1 true [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o103.getD i wz

end Pilot.Q103

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p103 : Pilot.NodesPK.ParamsP :=
  { q := 103, R := 15589, M := 1400037, a0 := 58633, n := 264422, n1 := 264422, hs := 51, t := PrimeAP.Cyclic.tab 103,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50],
    lb := [3060, 2754], w := [30, 27],
    m := [345579, 286947, 228315, 169684, 111051, 52420],
    bs := [117265, 175897, 234529, 293160, 351793, 410424],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
       bodyGT 51 30 25 81 30 345578 286945 228312 169680 111046 52414 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 51 27 345579 286947 228315 169684 111051 52420 fun cs =>
       bodyR 1 51 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs true true F)] }

end Pilot.Check95

namespace Pilot.Nd103
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 30 345578 286945 228312 169680 111046 52414 (Pilot.Q103.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q103.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q103.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q103.wr 1).P0, (Pilot.Q103.wr 1).W, (Pilot.Q103.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q103.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 3060 51 30 264422 0 true (Pilot.Q103.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (345579*51*30) (cm 51 30) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (345579*51*30) 51 30 (cm 51 30) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG2 51 30 25 cu (Pilot.Q103.wr 1) fun ok f2 =>
    recB2 0 1057471740 (ok && fitW 1057471740 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 345579 1530 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG2 51 30 25 cu (Pilot.Q103.wr 1) fun ok f2 =>
    recB2 0 1057471740 (ok && fitW 1057471740 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 98266596 true (extW 3060 51 30 32109 [313470] [(fldAt 0 1057471740 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG3 51 30 25 0 cu (Pilot.Q103.wr 1) (fldAt 0 1057471740 xGL2.val) fun ok f3 =>
    withChk 98266596 ok (extW 3060 51 30 32109 [254838] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG4 51 30 25 cu (fldAt 0 1057471740 xGL2.val) fun ok f4 =>
    recB2 98266596 698643900 (ok && fitW 698643900 [f4]) (extW 3060 51 30 32109 [196206] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG5 51 30 25 cu (Pilot.Q103.wr 1) (fldAt 98266596 698643900 xGL4.val) fun ok f5 f4h f5h =>
    recB2 98266596 339816060 (ok && fitW 339816060 [f4h, f5h]) (extW 3060 51 30 32109 [137575] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG67 51 30 25 cu (fldAt 0 1057471740 xGL2.val) (fldAt 98266596 339816060 xGL5.val) (fldAt 438082656 339816060 xGL5.val) fun ok f6 f7 =>
    withChk 196533192 ok (extW 3060 51 30 32109 [78942, 20311] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1057471740 xGL2.val
    (PrimeAP.RecordPair.store 98266596 98266596 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1057471740 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 98266596 98266596 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 98266596 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 98266596 true (extW 3060 51 30 32109 [313470] [(fldAt 0 1057471740 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 98266596 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG3 51 30 25 0 cu (Pilot.Q103.wr 1) (fldAt 0 1057471740 xGL2.val) fun ok f3 =>
    withChk 98266596 ok (extW 3060 51 30 32109 [254838] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 98266596 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 98266596 796910496 xGL4.val
    (PrimeAP.RecordPair.store 98266596 777898716 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 796910496 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 98266596 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 98266596 777898716 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 777898716 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 98266596 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 51 30 345579 286947 228315 169684 111051 52420 fun cu =>
    bodyG67 51 30 25 cu (fldAt 0 1057471740 xGL2.val) (fldAt 98266596 339816060 xGL5.val) (fldAt 438082656 339816060 xGL5.val) fun ok f6 f7 =>
    withChk 196533192 ok (extW 3060 51 30 32109 [78942, 20311] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 196533192 xGL67.val = true := by decide +kernel

end Pilot.Nd103
end
