import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word73
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S73

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw73
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 83066 2016 27 249198
    (hsOf Pilot.Q73.rs) Pilot.S73.l73)} := ⟨_, rfl⟩

end Pilot.Fw73

namespace Pilot.Q73
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw73

noncomputable def o73 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 374608 229480 0 fT.val,
    Words9.kind 27 374608 229480 1 fT.val,
    Words9.kind 27 374608 229480 2 fT.val,
    Words9.kind 27 374608 229480 3 fT.val,
    Words9.kind 27 374608 229480 4 fT.val⟩,
   ⟨wordB 36 29 9 374608 229480 0 0 0 0 true [f0.val],
    wordB 36 29 9 374608 229480 0 0 1 0 true [f0.val],
    wordB 36 29 9 374608 229480 0 0 2 0 true [f0.val],
    wordB 36 29 9 374608 229480 0 0 3 0 true [f0.val],
    wordB 36 29 9 374608 229480 0 0 4 0 true [f0.val]⟩,
   ⟨wordB 36 27 9 374608 229480 0 0 0 1 false [f1.val],
    wordB 36 27 9 374608 229480 0 0 1 1 false [f1.val],
    wordB 36 27 9 374608 229480 0 0 2 1 false [f1.val],
    wordB 36 27 9 374608 229480 0 0 3 1 false [f1.val],
    wordB 36 27 9 374608 229480 0 0 4 1 false [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o73.getD i wz

end Pilot.Q73

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p73 : Pilot.NodesPK.ParamsP :=
  { q := 73, R := 22085, M := 1400009, a0 := 83066, n := 374608, n1 := 374608, hs := 36, t := PrimeAP.Cyclic.tab 73,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35],
    lb := [2088, 1944], w := [29, 27],
    m := [489707, 406642, 323577, 240513, 157447, 74383],
    bs := [166131, 249196, 332261, 415325, 498391, 581455],
    pos1 := [true, false],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
       bodyGT 36 29 25 81 29 489706 406640 323574 240509 157442 74377 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 36 27 489707 406642 323577 240513 157447 74383 fun cs =>
       bodyR 1 36 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs false false F)] }

end Pilot.Check95

namespace Pilot.Nd73
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 29 489706 406640 323574 240509 157442 74377 (Pilot.Q73.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q73.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q73.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q73.wr 1).P0, (Pilot.Q73.wr 1).W, (Pilot.Q73.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q73.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 2088 36 29 374608 0 true (Pilot.Q73.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (489707*36*29) (cm 36 29) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (489707*36*29) 36 29 (cm 36 29) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG2 36 29 25 cu (Pilot.Q73.wr 1) fun ok f2 =>
    recB2 0 1022508216 (ok && fitW 1022508216 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 489707 1044 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG2 36 29 25 cu (Pilot.Q73.wr 1) fun ok f2 =>
    recB2 0 1022508216 (ok && fitW 1022508216 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 95244984 true (extW 2088 36 29 45611 [444096] [(fldAt 0 1022508216 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG3 36 29 25 0 cu (Pilot.Q73.wr 1) (fldAt 0 1022508216 xGL2.val) fun ok f3 =>
    withChk 95244984 ok (extW 2088 36 29 45611 [361031] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG4 36 29 25 cu (fldAt 0 1022508216 xGL2.val) fun ok f4 =>
    recB2 95244984 675628776 (ok && fitW 675628776 [f4]) (extW 2088 36 29 45611 [277966] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG5 36 29 25 cu (Pilot.Q73.wr 1) (fldAt 95244984 675628776 xGL4.val) fun ok f5 f4h f5h =>
    recB2 95244984 328749336 (ok && fitW 328749336 [f4h, f5h]) (extW 2088 36 29 45611 [194902] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG67 36 29 25 cu (fldAt 0 1022508216 xGL2.val) (fldAt 95244984 328749336 xGL5.val) (fldAt 423994320 328749336 xGL5.val) fun ok f6 f7 =>
    withChk 190489968 ok (extW 2088 36 29 45611 [111836, 28772] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1022508216 xGL2.val
    (PrimeAP.RecordPair.store 95244984 95244984 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1022508216 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 95244984 95244984 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 95244984 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 95244984 true (extW 2088 36 29 45611 [444096] [(fldAt 0 1022508216 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 95244984 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG3 36 29 25 0 cu (Pilot.Q73.wr 1) (fldAt 0 1022508216 xGL2.val) fun ok f3 =>
    withChk 95244984 ok (extW 2088 36 29 45611 [361031] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 95244984 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 95244984 770873760 xGL4.val
    (PrimeAP.RecordPair.store 95244984 752743656 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 770873760 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 95244984 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 95244984 752743656 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 752743656 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 95244984 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 36 29 489707 406642 323577 240513 157447 74383 fun cu =>
    bodyG67 36 29 25 cu (fldAt 0 1022508216 xGL2.val) (fldAt 95244984 328749336 xGL5.val) (fldAt 423994320 328749336 xGL5.val) fun ok f6 f7 =>
    withChk 190489968 ok (extW 2088 36 29 45611 [111836, 28772] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 190489968 xGL67.val = true := by decide +kernel

end Pilot.Nd73
end
