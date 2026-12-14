import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word89
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S89

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw89
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 67968 2508 27 203905
    (hsOf Pilot.Q89.rs) Pilot.S89.l89)} := ⟨_, rfl⟩

end Pilot.Fw89

namespace Pilot.Q89
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw89

noncomputable def o89 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 306523 187772 0 fT.val,
    Words9.kind 27 306523 187772 1 fT.val,
    Words9.kind 27 306523 187772 2 fT.val,
    Words9.kind 27 306523 187772 3 fT.val,
    Words9.kind 27 306523 187772 4 fT.val⟩,
   ⟨wordB 44 30 9 306523 187772 1 0 0 0 true [f0.val],
    wordB 44 30 9 306523 187772 1 0 1 0 true [f0.val],
    wordB 44 30 9 306523 187772 1 0 2 0 true [f0.val],
    wordB 44 30 9 306523 187772 1 0 3 0 true [f0.val],
    wordB 44 30 9 306523 187772 1 0 4 0 true [f0.val]⟩,
   ⟨wordB 44 27 9 306523 187772 1 0 0 1 true [f1.val],
    wordB 44 27 9 306523 187772 1 0 1 1 true [f1.val],
    wordB 44 27 9 306523 187772 1 0 2 1 true [f1.val],
    wordB 44 27 9 306523 187772 1 0 3 1 true [f1.val],
    wordB 44 27 9 306523 187772 1 0 4 1 true [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o89.getD i wz

end Pilot.Q89

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p89 : Pilot.NodesPK.ParamsP :=
  { q := 89, R := 18071, M := 1400015, a0 := 67968, n := 306523, n1 := 306523, hs := 44, t := PrimeAP.Cyclic.tab 89,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43],
    lb := [2640, 2376], w := [30, 27],
    m := [400628, 332661, 264694, 196728, 128760, 60794],
    bs := [135935, 203902, 271869, 339835, 407803, 475769],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
       bodyGT 44 30 25 81 30 400627 332659 264691 196724 128755 60788 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 44 27 400628 332661 264694 196728 128760 60794 fun cs =>
       bodyR 1 44 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs true true F)] }

end Pilot.Check95

namespace Pilot.Nd89
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 30 400627 332659 264691 196724 128755 60788 (Pilot.Q89.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q89.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q89.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q89.wr 1).P0, (Pilot.Q89.wr 1).W, (Pilot.Q89.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q89.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 2640 44 30 306523 0 true (Pilot.Q89.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (400628*44*30) (cm 44 30) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (400628*44*30) 44 30 (cm 44 30) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG2 44 30 25 cu (Pilot.Q89.wr 1) fun ok f2 =>
    recB2 0 1057657920 (ok && fitW 1057657920 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 400628 1320 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG2 44 30 25 cu (Pilot.Q89.wr 1) fun ok f2 =>
    recB2 0 1057657920 (ok && fitW 1057657920 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 98343344 true (extW 2640 44 30 37247 [363381] [(fldAt 0 1057657920 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG3 44 30 25 0 cu (Pilot.Q89.wr 1) (fldAt 0 1057657920 xGL2.val) fun ok f3 =>
    withChk 98343344 ok (extW 2640 44 30 37247 [295414] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG4 44 30 25 cu (fldAt 0 1057657920 xGL2.val) fun ok f4 =>
    recB2 98343344 698792160 (ok && fitW 698792160 [f4]) (extW 2640 44 30 37247 [227447] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG5 44 30 25 cu (Pilot.Q89.wr 1) (fldAt 98343344 698792160 xGL4.val) fun ok f5 f4h f5h =>
    recB2 98343344 339926400 (ok && fitW 339926400 [f4h, f5h]) (extW 2640 44 30 37247 [159481] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG67 44 30 25 cu (fldAt 0 1057657920 xGL2.val) (fldAt 98343344 339926400 xGL5.val) (fldAt 438269744 339926400 xGL5.val) fun ok f6 f7 =>
    withChk 196686688 ok (extW 2640 44 30 37247 [91513, 23547] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1057657920 xGL2.val
    (PrimeAP.RecordPair.store 98343344 98343344 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1057657920 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 98343344 98343344 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 98343344 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 98343344 true (extW 2640 44 30 37247 [363381] [(fldAt 0 1057657920 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 98343344 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG3 44 30 25 0 cu (Pilot.Q89.wr 1) (fldAt 0 1057657920 xGL2.val) fun ok f3 =>
    withChk 98343344 ok (extW 2640 44 30 37247 [295414] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 98343344 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 98343344 797135504 xGL4.val
    (PrimeAP.RecordPair.store 98343344 778196144 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 797135504 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 98343344 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 98343344 778196144 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 778196144 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 98343344 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 44 30 400628 332661 264694 196728 128760 60794 fun cu =>
    bodyG67 44 30 25 cu (fldAt 0 1057657920 xGL2.val) (fldAt 98343344 339926400 xGL5.val) (fldAt 438269744 339926400 xGL5.val) fun ok f6 f7 =>
    withChk 196686688 ok (extW 2640 44 30 37247 [91513, 23547] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 196686688 xGL67.val = true := by decide +kernel

end Pilot.Nd89
end
