import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word61
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S61

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw61
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 99671 1680 27 299015
    (hsOf Pilot.Q61.rs) Pilot.S61.l61)} := ⟨_, rfl⟩

end Pilot.Fw61

namespace Pilot.Q61
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw61

noncomputable def o61 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 449496 275356 0 fT.val,
    Words9.kind 27 449496 275356 1 fT.val,
    Words9.kind 27 449496 275356 2 fT.val,
    Words9.kind 27 449496 275356 3 fT.val,
    Words9.kind 27 449496 275356 4 fT.val⟩,
   ⟨wordB 30 29 9 449496 275356 2 1 0 0 true [f0.val],
    wordB 30 29 9 449496 275356 2 1 1 0 true [f0.val],
    wordB 30 29 9 449496 275356 2 1 2 0 true [f0.val],
    wordB 30 29 9 449496 275356 2 1 3 0 true [f0.val],
    wordB 30 29 9 449496 275356 2 1 4 0 true [f0.val]⟩,
   ⟨wordB 30 27 9 449496 275356 2 1 0 1 false [f1.val],
    wordB 30 27 9 449496 275356 2 1 1 1 true [f1.val],
    wordB 30 27 9 449496 275356 2 1 2 1 true [f1.val],
    wordB 30 27 9 449496 275356 2 1 3 1 true [f1.val],
    wordB 30 27 9 449496 275356 2 1 4 1 true [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o61.getD i wz

end Pilot.Q61

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p61 : Pilot.NodesPK.ParamsP :=
  { q := 61, R := 26500, M := 1400007, a0 := 99671, n := 449496, n1 := 449496, hs := 30, t := PrimeAP.Cyclic.tab 61,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],
    lb := [1740, 1620], w := [29, 27],
    m := [587682, 488012, 388342, 288673, 189002, 89333],
    bs := [199341, 299011, 398681, 498350, 598021, 697690],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
       bodyGT 30 29 25 81 29 587681 488010 388339 288669 188997 89327 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 30 27 587682 488012 388342 288673 189002 89333 fun cs =>
       bodyR 1 30 27 cs true
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs true true F)] }

end Pilot.Check95

namespace Pilot.Nd61
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 29 587681 488010 388339 288669 188997 89327 (Pilot.Q61.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q61.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q61.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q61.wr 1).P0, (Pilot.Q61.wr 1).W, (Pilot.Q61.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q61.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 1740 30 29 449496 0 true (Pilot.Q61.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (587682*30*29) (cm 30 29) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (587682*30*29) 30 29 (cm 30 29) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG2 30 29 25 cu (Pilot.Q61.wr 1) fun ok f2 =>
    recB2 0 1022566680 (ok && fitW 1022566680 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 587682 870 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG2 30 29 25 cu (Pilot.Q61.wr 1) fun ok f2 =>
    recB2 0 1022566680 (ok && fitW 1022566680 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 95368380 true (extW 1740 30 29 54805 [532877] [(fldAt 0 1022566680 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG3 30 29 25 0 cu (Pilot.Q61.wr 1) (fldAt 0 1022566680 xGL2.val) fun ok f3 =>
    withChk 95368380 ok (extW 1740 30 29 54805 [433207] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG4 30 29 25 cu (fldAt 0 1022566680 xGL2.val) fun ok f4 =>
    recB2 95368380 675715080 (ok && fitW 675715080 [f4]) (extW 1740 30 29 54805 [333537] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG5 30 29 25 cu (Pilot.Q61.wr 1) (fldAt 95368380 675715080 xGL4.val) fun ok f5 f4h f5h =>
    recB2 95368380 328863480 (ok && fitW 328863480 [f4h, f5h]) (extW 1740 30 29 54805 [233868] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG67 30 29 25 cu (fldAt 0 1022566680 xGL2.val) (fldAt 95368380 328863480 xGL5.val) (fldAt 424231860 328863480 xGL5.val) fun ok f6 f7 =>
    withChk 190736760 ok (extW 1740 30 29 54805 [134197, 34528] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1022566680 xGL2.val
    (PrimeAP.RecordPair.store 95368380 95368380 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1022566680 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 95368380 95368380 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 95368380 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 95368380 true (extW 1740 30 29 54805 [532877] [(fldAt 0 1022566680 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 95368380 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG3 30 29 25 0 cu (Pilot.Q61.wr 1) (fldAt 0 1022566680 xGL2.val) fun ok f3 =>
    withChk 95368380 ok (extW 1740 30 29 54805 [433207] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 95368380 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 95368380 771083460 xGL4.val
    (PrimeAP.RecordPair.store 95368380 753095340 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 771083460 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 95368380 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 95368380 753095340 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 753095340 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 95368380 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 30 29 587682 488012 388342 288673 189002 89333 fun cu =>
    bodyG67 30 29 25 cu (fldAt 0 1022566680 xGL2.val) (fldAt 95368380 328863480 xGL5.val) (fldAt 424231860 328863480 xGL5.val) fun ok f6 f7 =>
    withChk 190736760 ok (extW 1740 30 29 54805 [134197, 34528] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 190736760 xGL67.val = true := by decide +kernel

end Pilot.Nd61
end
