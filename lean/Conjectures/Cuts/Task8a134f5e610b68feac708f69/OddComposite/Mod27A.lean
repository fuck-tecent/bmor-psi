import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod51B1
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod51B2

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod27A at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_27_1_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec27 (rowsForMod 2) 1 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_27_1_19_eq : PLift (h1_27_1_19_v = buildAllH1Fast spec27 (rowsForMod 2) 1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_27_2_20_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec27 (rowsForMod 2) 2 20 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_27_2_20_eq : PLift (h1_27_2_20_v = buildAllH1Fast spec27 (rowsForMod 2) 2 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_2_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [2] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_2_ev_eq : PLift (s27_2_ev_v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [2] false true) := ⟨by decide +kernel⟩

noncomputable def sd27_2_ev : L3 := s27_2_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_2_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [2] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_2_od_eq : PLift (s27_2_od_v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [2] true false) := ⟨by decide +kernel⟩

noncomputable def sd27_2_od : L3 := s27_2_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_3_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [3] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_3_ev_eq : PLift (s27_3_ev_v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [3] false false) := ⟨by decide +kernel⟩

noncomputable def sd27_3_ev : L3 := s27_3_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_3_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [3] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_3_od_eq : PLift (s27_3_od_v = runC2TailHalfH1 spec27 h1_27_1_19_v 1 19 [3] true false) := ⟨by decide +kernel⟩

noncomputable def sd27_3_od : L3 := s27_3_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_4_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_2_20_v 2 20 [4] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_4_ev_eq : PLift (s27_4_ev_v = runC2TailHalfH1 spec27 h1_27_2_20_v 2 20 [4] false false) := ⟨by decide +kernel⟩

noncomputable def sd27_4_ev : L3 := s27_4_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_4_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec27 h1_27_2_20_v 2 20 [4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_4_od_eq : PLift (s27_4_od_v = runC2TailHalfH1 spec27 h1_27_2_20_v 2 20 [4] true false) := ⟨by decide +kernel⟩

noncomputable def sd27_4_od : L3 := s27_4_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec27 (rowsForMod 2) 3 18 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s27_567_eq : PLift (s27_567_v = runBatchTail spec27 (rowsForMod 2) 3 18 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd27_567 : L3 := s27_567_v

noncomputable def l27_1 : List LevelSum := (lookupTail spec27.st0 1 19 1 sd27_2_ev).getD []
noncomputable def l27_2 : List LevelSum := combC2Tail spec27.st0 2 1 19 19 sd27_2_ev sd27_2_od
noncomputable def l27_3 : List LevelSum := combC2Tail spec27.st0 3 1 19 19 sd27_3_ev sd27_3_od
noncomputable def l27_4 : List LevelSum := combC2Tail spec27.st0 4 2 20 20 sd27_4_ev sd27_4_od
noncomputable def l27_5 : List LevelSum := (lookupTail spec27.st0 3 18 5 sd27_567).getD []
noncomputable def l27_6 : List LevelSum := (lookupTail spec27.st0 3 18 6 sd27_567).getD []
noncomputable def l27_7 : List LevelSum := (lookupTail spec27.st0 3 18 7 sd27_567).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_27 : PLift ([
  (lookupTail spec27.st0 1 19 1 sd27_2_ev).isSome,
  (lookupRawGrp 2 sd27_2_ev).isSome,
  (lookupRawGrp 2 sd27_2_od).isSome,
  (lookupRawGrp 3 sd27_3_ev).isSome,
  (lookupRawGrp 3 sd27_3_od).isSome,
  (lookupRawGrp 4 sd27_4_ev).isSome,
  (lookupRawGrp 4 sd27_4_od).isSome,
  (lookupTail spec27.st0 3 18 5 sd27_567).isSome,
  (lookupTail spec27.st0 3 18 6 sd27_567).isSome,
  (lookupTail spec27.st0 3 18 7 sd27_567).isSome
].all id = true) := ⟨by decide +kernel⟩

end
end Certs
end EvenEightA524
