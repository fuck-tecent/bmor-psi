import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word97
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S97

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw97
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 62285 2736 27 186856
    (hsOf Pilot.Q97.rs) Pilot.S97.l97)} := ⟨_, rfl⟩

end Pilot.Fw97

namespace Pilot.Q97
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw97

noncomputable def o97 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 280893 172071 0 fT.val,
    Words9.kind 27 280893 172071 1 fT.val,
    Words9.kind 27 280893 172071 2 fT.val,
    Words9.kind 27 280893 172071 3 fT.val,
    Words9.kind 27 280893 172071 4 fT.val⟩,
   ⟨wordB 48 30 9 280893 172071 1 0 0 0 true [f0.val],
    wordB 48 30 9 280893 172071 1 0 1 0 true [f0.val],
    wordB 48 30 9 280893 172071 1 0 2 0 true [f0.val],
    wordB 48 30 9 280893 172071 1 0 3 0 true [f0.val],
    wordB 48 30 9 280893 172071 1 0 4 0 true [f0.val]⟩,
   ⟨wordB 48 27 9 280893 172071 1 0 0 1 true [f1.val],
    wordB 48 27 9 280893 172071 1 0 1 1 true [f1.val],
    wordB 48 27 9 280893 172071 1 0 2 1 true [f1.val],
    wordB 48 27 9 280893 172071 1 0 3 1 true [f1.val],
    wordB 48 27 9 280893 172071 1 0 4 1 true [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o97.getD i wz

end Pilot.Q97

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p97 : Pilot.NodesPK.ParamsP :=
  { q := 97, R := 16560, M := 1399986, a0 := 62285, n := 280893, n1 := 280893, hs := 48, t := PrimeAP.Cyclic.tab 97,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47],
    lb := [2880, 2592], w := [30, 27],
    m := [367104, 304820, 242536, 180253, 117968, 55685],
    bs := [124569, 186853, 249137, 311420, 373705, 435988],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
       bodyGT 48 30 25 81 30 367103 304818 242533 180249 117963 55679 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 48 27 367104 304820 242536 180253 117968 55685 fun cs =>
       bodyR 1 48 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs true true F)] }

end Pilot.Check95

namespace Pilot.Nd97
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 30 367103 304818 242533 180249 117963 55679 (Pilot.Q97.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q97.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q97.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q97.wr 1).P0, (Pilot.Q97.wr 1).W, (Pilot.Q97.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q97.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 2880 48 30 280893 0 true (Pilot.Q97.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (367104*48*30) (cm 48 30) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (367104*48*30) 48 30 (cm 48 30) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG2 48 30 25 cu (Pilot.Q97.wr 1) fun ok f2 =>
    recB2 0 1057259520 (ok && fitW 1057259520 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 367104 1440 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG2 48 30 25 cu (Pilot.Q97.wr 1) fun ok f2 =>
    recB2 0 1057259520 (ok && fitW 1057259520 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 98243328 true (extW 2880 48 30 34108 [332996] [(fldAt 0 1057259520 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG3 48 30 25 0 cu (Pilot.Q97.wr 1) (fldAt 0 1057259520 xGL2.val) fun ok f3 =>
    withChk 98243328 ok (extW 2880 48 30 34108 [270712] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG4 48 30 25 cu (fldAt 0 1057259520 xGL2.val) fun ok f4 =>
    recB2 98243328 698503680 (ok && fitW 698503680 [f4]) (extW 2880 48 30 34108 [208428] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG5 48 30 25 cu (Pilot.Q97.wr 1) (fldAt 98243328 698503680 xGL4.val) fun ok f5 f4h f5h =>
    recB2 98243328 339747840 (ok && fitW 339747840 [f4h, f5h]) (extW 2880 48 30 34108 [146145] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG67 48 30 25 cu (fldAt 0 1057259520 xGL2.val) (fldAt 98243328 339747840 xGL5.val) (fldAt 437991168 339747840 xGL5.val) fun ok f6 f7 =>
    withChk 196486656 ok (extW 2880 48 30 34108 [83860, 21577] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1057259520 xGL2.val
    (PrimeAP.RecordPair.store 98243328 98243328 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1057259520 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 98243328 98243328 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 98243328 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 98243328 true (extW 2880 48 30 34108 [332996] [(fldAt 0 1057259520 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 98243328 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG3 48 30 25 0 cu (Pilot.Q97.wr 1) (fldAt 0 1057259520 xGL2.val) fun ok f3 =>
    withChk 98243328 ok (extW 2880 48 30 34108 [270712] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 98243328 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 98243328 796747008 xGL4.val
    (PrimeAP.RecordPair.store 98243328 777739008 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 796747008 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 98243328 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 98243328 777739008 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 777739008 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 98243328 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 48 30 367104 304820 242536 180253 117968 55685 fun cu =>
    bodyG67 48 30 25 cu (fldAt 0 1057259520 xGL2.val) (fldAt 98243328 339747840 xGL5.val) (fldAt 437991168 339747840 xGL5.val) fun ok f6 f7 =>
    withChk 196486656 ok (extW 2880 48 30 34108 [83860, 21577] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 196486656 xGL67.val = true := by decide +kernel

end Pilot.Nd97
end
