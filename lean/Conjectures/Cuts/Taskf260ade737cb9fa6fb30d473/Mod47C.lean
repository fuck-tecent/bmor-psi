import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_47_4_20_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec47 (rowsForMod 0) 4 20 => List Nat) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_47_4_20_eq : PLift (h1_47_4_20_v = buildAllH1Fast spec47 (rowsForMod 0) 4 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_1_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec47 (rowsForMod 0) 2 16 [] true => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_1_eq : PLift (s47_1_v = runBatchTail spec47 (rowsForMod 0) 2 16 [] true) := ⟨by decide +kernel⟩

noncomputable def sd47_1 : L3 := s47_1_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_5_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec47 h1_47_4_20_v 4 20 [5] false false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_5_ev_eq : PLift (s47_5_ev_v = runC2TailHalfH1 spec47 h1_47_4_20_v 4 20 [5] false false) := ⟨by decide +kernel⟩

noncomputable def sd47_5_ev : L3 := s47_5_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_5_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec47 h1_47_4_20_v 4 20 [5] true false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_5_od_eq : PLift (s47_5_od_v = runC2TailHalfH1 spec47 h1_47_4_20_v 4 20 [5] true false) := ⟨by decide +kernel⟩

noncomputable def sd47_5_od : L3 := s47_5_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec47 (rowsForMod 0) 4 16 [6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_67_eq : PLift (s47_67_v = runBatchTail spec47 (rowsForMod 0) 4 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd47_67 : L3 := s47_67_v

end
end Certs
end F260
