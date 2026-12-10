import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod49A

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_45_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [4, 5] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_45_ev_eq : PLift (s49_45_ev_v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [4, 5] false false) := ⟨by decide +kernel⟩

noncomputable def sd49_45_ev : L3 := s49_45_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_45_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [4, 5] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_45_od_eq : PLift (s49_45_od_v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [4, 5] true false) := ⟨by decide +kernel⟩

noncomputable def sd49_45_od : L3 := s49_45_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec49 (rowsForMod 0) 3 20 [6, 7] true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_67_eq : PLift (s49_67_v = runBatchTail spec49 (rowsForMod 0) 3 20 [6, 7] true) := ⟨by decide +kernel⟩

noncomputable def sd49_67 : L3 := s49_67_v

noncomputable def l49_1 : List LevelSum := (lookupTail spec49.st0 3 20 1 sd49_67).getD []
noncomputable def l49_2 : List LevelSum := combC2Tail spec49.st0 2 3 21 20 sd49_23_ev sd49_23_od
noncomputable def l49_3 : List LevelSum := combC2Tail spec49.st0 3 3 21 20 sd49_23_ev sd49_23_od
noncomputable def l49_4 : List LevelSum := combC2Tail spec49.st0 4 3 21 20 sd49_45_ev sd49_45_od
noncomputable def l49_5 : List LevelSum := combC2Tail spec49.st0 5 3 21 20 sd49_45_ev sd49_45_od
noncomputable def l49_6 : List LevelSum := (lookupTail spec49.st0 3 20 6 sd49_67).getD []
noncomputable def l49_7 : List LevelSum := (lookupTail spec49.st0 3 20 7 sd49_67).getD []
set_option maxHeartbeats 0 in
noncomputable def kSome_49 : PLift ([
  (lookupTail spec49.st0 3 20 1 sd49_67).isSome,
  (lookupRawGrp 2 sd49_23_ev).isSome,
  (lookupRawGrp 2 sd49_23_od).isSome,
  (lookupRawGrp 3 sd49_23_ev).isSome,
  (lookupRawGrp 3 sd49_23_od).isSome,
  (lookupRawGrp 4 sd49_45_ev).isSome,
  (lookupRawGrp 4 sd49_45_od).isSome,
  (lookupRawGrp 5 sd49_45_ev).isSome,
  (lookupRawGrp 5 sd49_45_od).isSome,
  (lookupTail spec49.st0 3 20 6 sd49_67).isSome,
  (lookupTail spec49.st0 3 20 7 sd49_67).isSome
].all id = true) := ⟨by decide +kernel⟩

end
end Certs
end A524
