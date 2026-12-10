import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A2

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_13_1_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec13 (rowsForMod 9) 1 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_13_1_19_eq : PLift (h1_13_1_19_v = buildAllH1Fast spec13 (rowsForMod 9) 1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_13_3_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec13 (rowsForMod 9) 3 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_13_3_19_eq : PLift (h1_13_3_19_v = buildAllH1Fast spec13 (rowsForMod 9) 3 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec13 h1_13_1_19_v 1 19 [2, 3, 4] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_234_ev_eq : PLift (s13_234_ev_v = runC2TailHalfH1 spec13 h1_13_1_19_v 1 19 [2, 3, 4] false true) := ⟨by decide +kernel⟩

noncomputable def sd13_234_ev : L3 := s13_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec13 h1_13_1_19_v 1 19 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_234_od_eq : PLift (s13_234_od_v = runC2TailHalfH1 spec13 h1_13_1_19_v 1 19 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd13_234_od : L3 := s13_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_5_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec13 h1_13_3_19_v 3 19 [5] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_5_ev_eq : PLift (s13_5_ev_v = runC2TailHalfH1 spec13 h1_13_3_19_v 3 19 [5] false false) := ⟨by decide +kernel⟩

noncomputable def sd13_5_ev : L3 := s13_5_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_5_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec13 h1_13_3_19_v 3 19 [5] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_5_od_eq : PLift (s13_5_od_v = runC2TailHalfH1 spec13 h1_13_3_19_v 3 19 [5] true false) := ⟨by decide +kernel⟩

noncomputable def sd13_5_od : L3 := s13_5_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec13 (rowsForMod 9) 4 16 [6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s13_67_eq : PLift (s13_67_v = runBatchTail spec13 (rowsForMod 9) 4 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd13_67 : L3 := s13_67_v

end
end Certs
end F260
