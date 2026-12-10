import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod49D1
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod49D2

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod51A at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_51_2_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec51 (rowsForMod 1) 2 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_51_2_19_eq : PLift (h1_51_2_19_v = buildAllH1Fast spec51 (rowsForMod 1) 2 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_51_3_21_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec51 (rowsForMod 1) 3 21 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_51_3_21_eq : PLift (h1_51_3_21_v = buildAllH1Fast spec51 (rowsForMod 1) 3 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_2_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec51 h1_51_2_19_v 2 19 [2] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_2_ev_eq : PLift (s51_2_ev_v = runC2TailHalfH1 spec51 h1_51_2_19_v 2 19 [2] false true) := ⟨by decide +kernel⟩

noncomputable def sd51_2_ev : L3 := s51_2_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_2_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec51 h1_51_2_19_v 2 19 [2] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_2_od_eq : PLift (s51_2_od_v = runC2TailHalfH1 spec51 h1_51_2_19_v 2 19 [2] true false) := ⟨by decide +kernel⟩

noncomputable def sd51_2_od : L3 := s51_2_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_345_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec51 h1_51_3_21_v 3 21 [3, 4, 5] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_345_ev_eq : PLift (s51_345_ev_v = runC2TailHalfH1 spec51 h1_51_3_21_v 3 21 [3, 4, 5] false false) := ⟨by decide +kernel⟩

noncomputable def sd51_345_ev : L3 := s51_345_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_345_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec51 h1_51_3_21_v 3 21 [3, 4, 5] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_345_od_eq : PLift (s51_345_od_v = runC2TailHalfH1 spec51 h1_51_3_21_v 3 21 [3, 4, 5] true false) := ⟨by decide +kernel⟩

noncomputable def sd51_345_od : L3 := s51_345_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec51 (rowsForMod 1) 3 20 [6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s51_67_eq : PLift (s51_67_v = runBatchTail spec51 (rowsForMod 1) 3 20 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd51_67 : L3 := s51_67_v

noncomputable def l51_1 : List LevelSum := (lookupTail spec51.st0 2 19 1 sd51_2_ev).getD []
noncomputable def l51_2 : List LevelSum := combC2Tail spec51.st0 2 2 19 19 sd51_2_ev sd51_2_od
noncomputable def l51_3 : List LevelSum := combC2Tail spec51.st0 3 3 21 20 sd51_345_ev sd51_345_od
noncomputable def l51_4 : List LevelSum := combC2Tail spec51.st0 4 3 21 20 sd51_345_ev sd51_345_od
noncomputable def l51_5 : List LevelSum := combC2Tail spec51.st0 5 3 21 20 sd51_345_ev sd51_345_od
noncomputable def l51_6 : List LevelSum := (lookupTail spec51.st0 3 20 6 sd51_67).getD []
noncomputable def l51_7 : List LevelSum := (lookupTail spec51.st0 3 20 7 sd51_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_51 : PLift ([
  (lookupTail spec51.st0 2 19 1 sd51_2_ev).isSome,
  (lookupRawGrp 2 sd51_2_ev).isSome,
  (lookupRawGrp 2 sd51_2_od).isSome,
  (lookupRawGrp 3 sd51_345_ev).isSome,
  (lookupRawGrp 3 sd51_345_od).isSome,
  (lookupRawGrp 4 sd51_345_ev).isSome,
  (lookupRawGrp 4 sd51_345_od).isSome,
  (lookupRawGrp 5 sd51_345_ev).isSome,
  (lookupRawGrp 5 sd51_345_od).isSome,
  (lookupTail spec51.st0 3 20 6 sd51_67).isSome,
  (lookupTail spec51.st0 3 20 7 sd51_67).isSome
].all id = true) := ⟨by decide +kernel⟩

end
end Certs
end EvenEightA524
