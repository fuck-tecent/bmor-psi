import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Word71
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.PairStore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.S71

/-! Real cyclic words and extracts. Adapted from wanyank's Nd69, Nd69x0–2
and K23 in Task6e0f1bf5168b5b9e6f14218d, Apache-2.0. -/

noncomputable section

namespace Pilot.Fw71
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9

noncomputable def fT : {v : Nat // v = catS 27 20 (leavesT 85435 1960 27 256306
    (hsOf Pilot.Q71.rs) Pilot.S71.l71)} := ⟨_, rfl⟩

end Pilot.Fw71

namespace Pilot.Q71
open Pilot Pilot.SegP Pilot.WordsP Pilot.Seg9 Pilot.Fw71

noncomputable def o71 : List Pilot.Check95.WR :=
  [⟨Words9.kind 27 385294 236027 0 fT.val,
    Words9.kind 27 385294 236027 1 fT.val,
    Words9.kind 27 385294 236027 2 fT.val,
    Words9.kind 27 385294 236027 3 fT.val,
    Words9.kind 27 385294 236027 4 fT.val⟩,
   ⟨wordB 35 29 9 385294 236027 1 2 0 0 true [f0.val],
    wordB 35 29 9 385294 236027 1 2 1 0 true [f0.val],
    wordB 35 29 9 385294 236027 1 2 2 0 true [f0.val],
    wordB 35 29 9 385294 236027 1 2 3 0 true [f0.val],
    wordB 35 29 9 385294 236027 1 2 4 0 true [f0.val]⟩,
   ⟨wordB 35 27 9 385294 236027 1 2 0 1 false [f1.val],
    wordB 35 27 9 385294 236027 1 2 1 1 false [f1.val],
    wordB 35 27 9 385294 236027 1 2 2 1 true [f1.val],
    wordB 35 27 9 385294 236027 1 2 3 1 true [f1.val],
    wordB 35 27 9 385294 236027 1 2 4 1 false [f1.val]⟩]

noncomputable def wz : Pilot.Check95.WR := ⟨0, 0, 0, 0, 0⟩
noncomputable def wr (i : Nat) : Pilot.Check95.WR := o71.getD i wz

end Pilot.Q71

namespace Pilot.Check95
open Pilot Pilot.ChainH Pilot.ChainPX Pilot.NodesU Pilot.NodesP Pilot.CheckP

noncomputable def p71 : Pilot.NodesPK.ParamsP :=
  { q := 71, R := 22715, M := 1400024, a0 := 85435, n := 385294, n1 := 385294, hs := 35, t := PrimeAP.Cyclic.tab 71,
    slot := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34],
    lb := [2030, 1890], w := [29, 27],
    m := [503689, 418255, 332821, 247388, 161953, 76520],
    bs := [170869, 256303, 341737, 427170, 512605, 598038],
    pos1 := [true, true],
    outs := fun o =>
     [(o.getD 1 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
       bodyGT 35 29 25 81 29 503688 418253 332818 247384 161948 76514 cu
         (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) fun _ F => F),
      (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A ::
      (cstS 35 27 503689 418255 332821 247388 161953 76520 fun cs =>
       bodyR 1 35 27 cs false
         (o.getD 2 ⟨0, 0, 0, 0, 0⟩) fun _ F => fixR cs false true F)] }

end Pilot.Check95

namespace Pilot.Nd71
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95
open Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

theorem kTk : okT 81 29 503688 418253 332818 247384 161948 76514 (Pilot.Q71.wr 0) = true := by
  decide +kernel

noncomputable def wGA : {v : Nat // v = (Pilot.Q71.wr 1).A} := ⟨_, by rfl⟩

noncomputable def wGAm : {v : Nat // v = (Pilot.Q71.wr 1).Am} := ⟨_, by rfl⟩

noncomputable def wG : Pilot.Check95.WR := ⟨(Pilot.Q71.wr 1).P0, (Pilot.Q71.wr 1).W, (Pilot.Q71.wr 1).R1, wGA.val, wGAm.val⟩
theorem wG_eq : wG = Pilot.Q71.wr 1 := by
  unfold wG
  rw [wGA.property, wGAm.property]

noncomputable def x1aG : {v : Nat // v = Pilot.NodesPK.rec1 2030 35 29 385294 0 true (Pilot.Q71.wr 1).A} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [← wG_eq]; whnf

noncomputable def wGU : {v : Nat // v = PrimeAP.Frugal.fstProd (503689*35*29) (cm 35 29) wG} := ⟨_, by rfl⟩

noncomputable def wGV : {v : Nat // v = PrimeAP.Frugal.sndProd (503689*35*29) 35 29 (cm 35 29) wG} := ⟨_, by rfl⟩
noncomputable def originalG2 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG2 35 29 25 cu (Pilot.Q71.wr 1) fun ok f2 =>
    recB2 0 1022488670 (ok && fitW 1022488670 [f2]) 0 [f2]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG2]; rw [PrimeAP.LazyMask.useU]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def holdG2 : {v : Nat // v = PrimeAP.Half.pack 503689 1015 originalG2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def xGL2 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG2 35 29 25 cu (Pilot.Q71.wr 1) fun ok f2 =>
    recB2 0 1022488670 (ok && fitW 1022488670 [f2]) 0 [f2]} :=
  ⟨_, (PrimeAP.Half.sound holdG2.property).trans originalG2.property⟩

noncomputable def origGL2x : {v : Nat // v = withChk 95264680 true (extW 2030 35 29 46924 [456765] [(fldAt 0 1022488670 xGL2.val)])} := ⟨_, rfl⟩

noncomputable def origGL3 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG3 35 29 25 0 cu (Pilot.Q71.wr 1) (fldAt 0 1022488670 xGL2.val) fun ok f3 =>
    withChk 95264680 ok (extW 2030 35 29 46924 [371331] [f3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 6; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG3, PrimeAP.LazyMask.useU]

noncomputable def xGL4 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG4 35 29 25 cu (fldAt 0 1022488670 xGL2.val) fun ok f4 =>
    recB2 95264680 675626630 (ok && fitW 675626630 [f4]) (extW 2030 35 29 46924 [285897] [f4]) [f4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.ShortMul.useG4, PrimeAP.LazyMask.useU]

noncomputable def xGL5 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG5 35 29 25 cu (Pilot.Q71.wr 1) (fldAt 95264680 675626630 xGL4.val) fun ok f5 f4h f5h =>
    recB2 95264680 328764590 (ok && fitW 328764590 [f4h, f5h]) (extW 2030 35 29 46924 [200464] [f5]) [f4h, f5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; (conv => arg 9; ext cu; arg 5; rw [← wG_eq]); rw [PrimeAP.ShortMul.useG5, PrimeAP.LazyMask.useU]

noncomputable def origGL67 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG67 35 29 25 cu (fldAt 0 1022488670 xGL2.val) (fldAt 95264680 328764590 xGL5.val) (fldAt 424029270 328764590 xGL5.val) fun ok f6 f7 =>
    withChk 190529360 ok (extW 2030 35 29 46924 [115029, 29596] [f6, f7])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; rw [PrimeAP.LazyMask.useU]



set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG2 : {v : Nat // v = PrimeAP.RecordPair.store 0 1022488670 xGL2.val
    (PrimeAP.RecordPair.store 95264680 95264680 origGL2x.val origGL3.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL2 : ckTop 1022488670 xGL2.val = true :=
  PrimeAP.RecordPair.pass reportG2.property (by decide +kernel)

noncomputable def reportG2x : {v : Nat // v = PrimeAP.RecordPair.store 95264680 95264680 origGL2x.val origGL3.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG2.property⟩

theorem passG2x : ckTop 95264680 origGL2x.val = true :=
  PrimeAP.RecordPair.pass reportG2x.property (by decide +kernel)

noncomputable def xGL2x : {v : Nat // v = withChk 95264680 true (extW 2030 35 29 46924 [456765] [(fldAt 0 1022488670 xGL2.val)])} :=
  ⟨_, (PrimeAP.RecordPair.leftExact reportG2x.property passG2x).trans origGL2x.property⟩

theorem kGL2x : ckTop 95264680 xGL2x.val = true := by decide +kernel

noncomputable def xGL3 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG3 35 29 25 0 cu (Pilot.Q71.wr 1) (fldAt 0 1022488670 xGL2.val) fun ok f3 =>
    withChk 95264680 ok (extW 2030 35 29 46924 [371331] [f3])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG2x.property).trans origGL3.property⟩

theorem kGL3 : ckTop 95264680 xGL3.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
noncomputable def reportG4 : {v : Nat // v = PrimeAP.RecordPair.store 95264680 770891310 xGL4.val
    (PrimeAP.RecordPair.store 95264680 752793860 xGL5.val origGL67.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem kGL4 : ckTop 770891310 xGL4.val = true :=
  PrimeAP.RecordPair.pass reportG4.property (by decide +kernel)

noncomputable def xGL4v : {v : Nat // v = fldAt 0 95264680 xGL4.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG4.property⟩

noncomputable def reportG5 : {v : Nat // v = PrimeAP.RecordPair.store 95264680 752793860 xGL5.val origGL67.val} :=
  ⟨_, PrimeAP.RecordPair.right reportG4.property⟩

theorem kGL5 : ckTop 752793860 xGL5.val = true :=
  PrimeAP.RecordPair.pass reportG5.property (by decide +kernel)

noncomputable def xGL5v : {v : Nat // v = fldAt 0 95264680 xGL5.val} :=
  ⟨_, PrimeAP.RecordPair.left reportG5.property⟩

noncomputable def xGL67 : {v : Nat // v = cstU 35 29 503689 418255 332821 247388 161953 76520 fun cu =>
    bodyG67 35 29 25 cu (fldAt 0 1022488670 xGL2.val) (fldAt 95264680 328764590 xGL5.val) (fldAt 424029270 328764590 xGL5.val) fun ok f6 f7 =>
    withChk 190529360 ok (extW 2030 35 29 46924 [115029, 29596] [f6, f7])} :=
  ⟨_, (PrimeAP.RecordPair.right reportG5.property).trans origGL67.property⟩

theorem kGL67 : ckTop 190529360 xGL67.val = true := by decide +kernel

end Pilot.Nd71
end
