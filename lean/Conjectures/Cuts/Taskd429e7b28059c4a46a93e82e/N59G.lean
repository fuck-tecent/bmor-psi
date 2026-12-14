import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word59
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S59

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw59
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 103113 1624 27 309339
    (hsOf Pilot.Q59.rs) Pilot.S59.l59)} := ⟨_, rfl⟩

end Pilot.Fw59

namespace Pilot.Q59
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw59

noncomputable def o59 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 465016 284863 0 fT.val,
    Words9.kind 27 465016 284863 1 fT.val,
    Words9.kind 27 465016 284863 2 fT.val,
    Words9.kind 27 465016 284863 3 fT.val,
    Words9.kind 27 465016 284863 4 fT.val⟩,
   ⟨wordB 29 29 9 465016 284863 0 0 0 0 true [f0.val],
    wordB 29 29 9 465016 284863 0 0 1 0 true [f0.val],
    wordB 29 29 9 465016 284863 0 0 2 0 true [f0.val],
    wordB 29 29 9 465016 284863 0 0 3 0 true [f0.val],
    wordB 29 29 9 465016 284863 0 0 4 0 true [f0.val]⟩,
   ⟨wordB 29 27 9 465016 284863 0 0 0 1 false [f1.val],
    wordB 29 27 9 465016 284863 0 0 1 1 false [f1.val],
    wordB 29 27 9 465016 284863 0 0 2 1 true [f1.val],
    wordB 29 27 9 465016 284863 0 0 3 1 false [f1.val],
    wordB 29 27 9 465016 284863 0 0 4 1 false [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o59.getD i wz

end Pilot.Q59

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p59 : Pilot.NodesPK.ParamsP :=
  { q := 59, R := 27415, M := 1400003, a0 := 103113, n := 465016, n1 := 465016, hs := 29, t := PrimeAP.Cyclic.tab 59,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28],
    lb := [1682, 1566], w := [29, 27],
    m := [607983, 504871, 401759, 298648, 195535, 92424],
    bs := [206225, 309337, 412449, 515560, 618673, 721784],
    pos1 := [true, false],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
       bodyGT 29 29 25 81 29 607982 504869 401756 298644 195530 92418 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 29 27 607983 504871 401759 298648 195535 92424 fun cs =>
       bodyR 1 29 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs false false F)] }

end Pilot.Check95

namespace Pilot.Nd59
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 29 607982 504869 401756 298644 195530 92418 (Pilot.Q59.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q59.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q59.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q59.wr 1).P0, (Pilot.Q59.wr 1).W, (Pilot.Q59.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q59.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 1682 29 29 465016 0 true (Pilot.Q59.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (607983*29*29) (cm 29 29) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (607983*29*29) 29 29 (cm 29 29) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG2 29 29 25 cu (Pilot.Q59.wr 1) fun ok f2 =>
    recB2 0 1022627406 (ok && fitW 1022627406 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 607983 841 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG2 29 29 25 cu (Pilot.Q59.wr 1) fun ok f2 =>
    recB2 0 1022627406 (ok && fitW 1022627406 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 95390280 true (extW 1682 29 29 56708 [551275] [(fldAt 0 1022627406 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG3 29 29 25 0 cu (Pilot.Q59.wr 1) (fldAt 0 1022627406 xGL2.val) fun ok f3 =>
    withChk 95390280 ok (extW 1682 29 29 56708 [448163] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG4 29 29 25 cu (fldAt 0 1022627406 xGL2.val) fun ok f4 =>
    recB2 95390280 675758638 (ok && fitW 675758638 [f4]) (extW 1682 29 29 56708 [345051] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG5 29 29 25 cu (Pilot.Q59.wr 1) (fldAt 95390280 675758638 xGL4.val) fun ok f5 f4h f5h =>
    recB2 95390280 328889870 (ok && fitW 328889870 [f4h, f5h]) (extW 1682 29 29 56708 [241940] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG67 29 29 25 cu (fldAt 0 1022627406 xGL2.val) (fldAt 95390280 328889870 xGL5.val) (fldAt 424280150 328889870 xGL5.val) fun ok f6 f7 =>
    withChk 190780560 ok (extW 1682 29 29 56708 [138827, 35716] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1022627406 xGL2.val
    (PrimeAP.RecordPair.store 95390280 95390280 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1022627406 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 95390280 95390280 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 95390280 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 95390280 true (extW 1682 29 29 56708 [551275] [(fldAt 0 1022627406 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 95390280 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG3 29 29 25 0 cu (Pilot.Q59.wr 1) (fldAt 0 1022627406 xGL2.val) fun ok f3 =>
    withChk 95390280 ok (extW 1682 29 29 56708 [448163] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 95390280 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 95390280 771148918 xGL4.val
    (PrimeAP.RecordPair.store 95390280 753170020 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 771148918 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 95390280 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 95390280 753170020 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 753170020 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 95390280 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 29 29 607983 504871 401759 298648 195535 92424 fun cu =>
    bodyG67 29 29 25 cu (fldAt 0 1022627406 xGL2.val) (fldAt 95390280 328889870 xGL5.val) (fldAt 424280150 328889870 xGL5.val) fun ok f6 f7 =>
    withChk 190780560 ok (extW 1682 29 29 56708 [138827, 35716] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 190780560 xGL67.val = true := by decide +kernel

end Pilot.Nd59
end
