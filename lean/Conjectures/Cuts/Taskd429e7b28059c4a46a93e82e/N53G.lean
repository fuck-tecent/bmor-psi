import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word53
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S53

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw53
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 114998 1456 27 344996
    (hsOf Pilot.Q53.rs) Pilot.S53.l53)} := ⟨_, rfl⟩

end Pilot.Fw53

namespace Pilot.Q53
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw53

noncomputable def o53 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 518616 317698 0 fT.val,
    Words9.kind 27 518616 317698 1 fT.val,
    Words9.kind 27 518616 317698 2 fT.val,
    Words9.kind 27 518616 317698 3 fT.val,
    Words9.kind 27 518616 317698 4 fT.val⟩,
   ⟨wordB 26 29 9 518616 317698 2 2 0 0 true [f0.val],
    wordB 26 29 9 518616 317698 2 2 1 0 true [f0.val],
    wordB 26 29 9 518616 317698 2 2 2 0 true [f0.val],
    wordB 26 29 9 518616 317698 2 2 3 0 true [f0.val],
    wordB 26 29 9 518616 317698 2 2 4 0 true [f0.val]⟩,
   ⟨wordB 26 27 9 518616 317698 2 2 0 1 false [f1.val],
    wordB 26 27 9 518616 317698 2 2 1 1 true [f1.val],
    wordB 26 27 9 518616 317698 2 2 2 1 true [f1.val],
    wordB 26 27 9 518616 317698 2 2 3 1 false [f1.val],
    wordB 26 27 9 518616 317698 2 2 4 1 true [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o53.getD i wz

end Pilot.Q53

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p53 : Pilot.NodesPK.ParamsP :=
  { q := 53, R := 30575, M := 1399991, a0 := 114998, n := 518616, n1 := 518616, hs := 26, t := PrimeAP.Cyclic.tab 53,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
    lb := [1508, 1404], w := [29, 27],
    m := [678101, 563104, 448107, 333111, 218113, 103117],
    bs := [229995, 344992, 459989, 574985, 689983, 804979],
    pos1 := [true, false],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
       bodyGT 26 29 25 81 29 678100 563102 448104 333107 218108 103111 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 26 27 678101 563104 448107 333111 218113 103117 fun cs =>
       bodyR 1 26 27 cs true
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs true false F)] }

end Pilot.Check95

namespace Pilot.Nd53
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 29 678100 563102 448104 333107 218108 103111 (Pilot.Q53.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q53.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q53.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q53.wr 1).P0, (Pilot.Q53.wr 1).W, (Pilot.Q53.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q53.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 1508 26 29 518616 0 true (Pilot.Q53.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (678101*26*29) (cm 26 29) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (678101*26*29) 26 29 (cm 26 29) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG2 26 29 25 cu (Pilot.Q53.wr 1) fun ok f2 =>
    recB2 0 1022576308 (ok && fitW 1022576308 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 678101 754 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG2 26 29 25 cu (Pilot.Q53.wr 1) fun ok f2 =>
    recB2 0 1022576308 (ok && fitW 1022576308 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 95435912 true (extW 1508 26 29 63282 [614819] [(fldAt 0 1022576308 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG3 26 29 25 0 cu (Pilot.Q53.wr 1) (fldAt 0 1022576308 xGL2.val) fun ok f3 =>
    withChk 95435912 ok (extW 1508 26 29 63282 [499822] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG4 26 29 25 cu (fldAt 0 1022576308 xGL2.val) fun ok f4 =>
    recB2 95435912 675745356 (ok && fitW 675745356 [f4]) (extW 1508 26 29 63282 [384825] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG5 26 29 25 cu (Pilot.Q53.wr 1) (fldAt 95435912 675745356 xGL4.val) fun ok f5 f4h f5h =>
    recB2 95435912 328914404 (ok && fitW 328914404 [f4h, f5h]) (extW 1508 26 29 63282 [269829] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG67 26 29 25 cu (fldAt 0 1022576308 xGL2.val) (fldAt 95435912 328914404 xGL5.val) (fldAt 424350316 328914404 xGL5.val) fun ok f6 f7 =>
    withChk 190871824 ok (extW 1508 26 29 63282 [154831, 39835] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1022576308 xGL2.val
    (PrimeAP.RecordPair.store 95435912 95435912 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1022576308 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 95435912 95435912 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 95435912 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 95435912 true (extW 1508 26 29 63282 [614819] [(fldAt 0 1022576308 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 95435912 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG3 26 29 25 0 cu (Pilot.Q53.wr 1) (fldAt 0 1022576308 xGL2.val) fun ok f3 =>
    withChk 95435912 ok (extW 1508 26 29 63282 [499822] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 95435912 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 95435912 771181268 xGL4.val
    (PrimeAP.RecordPair.store 95435912 753264720 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 771181268 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 95435912 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 95435912 753264720 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 753264720 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 95435912 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 26 29 678101 563104 448107 333111 218113 103117 fun cu =>
    bodyG67 26 29 25 cu (fldAt 0 1022576308 xGL2.val) (fldAt 95435912 328914404 xGL5.val) (fldAt 424350316 328914404 xGL5.val) fun ok f6 f7 =>
    withChk 190871824 ok (extW 1508 26 29 63282 [154831, 39835] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 190871824 xGL67.val = true := by decide +kernel

end Pilot.Nd53
end
