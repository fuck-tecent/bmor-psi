import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_11_1_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec11 (rowsForMod 10) 1 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_11_1_19_eq : PLift (h1_11_1_19_v = buildAllH1Fast spec11 (rowsForMod 10) 1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_11_2_18_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec11 (rowsForMod 10) 2 18 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_11_2_18_eq : PLift (h1_11_2_18_v = buildAllH1Fast spec11 (rowsForMod 10) 2 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_1_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec11 (rowsForMod 10) 0 16 [] true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_1_eq : PLift (s11_1_v = runBatchTail spec11 (rowsForMod 10) 0 16 [] true) := ⟨by decide +kernel⟩

noncomputable def sd11_1 : L3 := s11_1_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec11 h1_11_1_19_v 1 19 [2, 3, 4] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_234_ev_eq : PLift (s11_234_ev_v = runC2TailHalfH1 spec11 h1_11_1_19_v 1 19 [2, 3, 4] false false) := ⟨by decide +kernel⟩

noncomputable def sd11_234_ev : L3 := s11_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec11 h1_11_1_19_v 1 19 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_234_od_eq : PLift (s11_234_od_v = runC2TailHalfH1 spec11 h1_11_1_19_v 1 19 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd11_234_od : L3 := s11_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_5_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec11 h1_11_2_18_v 2 18 [5] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_5_ev_eq : PLift (s11_5_ev_v = runC2TailHalfH1 spec11 h1_11_2_18_v 2 18 [5] false false) := ⟨by decide +kernel⟩

noncomputable def sd11_5_ev : L3 := s11_5_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_5_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec11 h1_11_2_18_v 2 18 [5] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_5_od_eq : PLift (s11_5_od_v = runC2TailHalfH1 spec11 h1_11_2_18_v 2 18 [5] true false) := ⟨by decide +kernel⟩

noncomputable def sd11_5_od : L3 := s11_5_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec11 (rowsForMod 10) 3 16 [6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s11_67_eq : PLift (s11_67_v = runBatchTail spec11 (rowsForMod 10) 3 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd11_67 : L3 := s11_67_v

end
end Certs
end F260
