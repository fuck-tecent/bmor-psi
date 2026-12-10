import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3CD

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b1_v : C43St := by guard_target = (fun _ : ?v = c43Fwd spec43 (rowsForMod 1) 3 21 2 true => C43St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b1_eq : PLift (s43_2345_od_b1_v = c43Fwd spec43 (rowsForMod 1) 3 21 2 true) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b2_v : C43St := by guard_target = (fun _ : ?v = c43SqOp (21 * lenK 3 2 + 1) s43_2345_od_b1_v => C43St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b2_eq : PLift (s43_2345_od_b2_v = c43SqOp (21 * lenK 3 2 + 1) s43_2345_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = c43Finish 3 21 2 true (summarizeTail spec43.st0) s43_2345_od_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s2_eq : PLift (s43_2345_od_s2_v = c43Finish 3 21 2 true (summarizeTail spec43.st0) s43_2345_od_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = c43Finish 3 21 3 true (summarizeTail spec43.st0) (c43MulOp (21 * lenK 3 3 + 1) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b2_v) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s3_eq : PLift (s43_2345_od_s3_v = c43Finish 3 21 3 true (summarizeTail spec43.st0) (c43MulOp (21 * lenK 3 3 + 1) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b2_v) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b1_v))) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b4_v : C43St := by guard_target = (fun _ : ?v = c43SqOp (21 * lenK 3 4 + 1) (c43Mask (21 * lenK 3 4 + 1) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b2_v)) => C43St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_b4_eq : PLift (s43_2345_od_b4_v = c43SqOp (21 * lenK 3 4 + 1) (c43Mask (21 * lenK 3 4 + 1) (c43Mask (21 * lenK 3 3 + 1) s43_2345_od_b2_v))) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = c43Finish 3 21 4 true (summarizeTail spec43.st0) s43_2345_od_b4_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s4_eq : PLift (s43_2345_od_s4_v = c43Finish 3 21 4 true (summarizeTail spec43.st0) s43_2345_od_b4_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s5_v : List (List Nat) := by guard_target = (fun _ : ?v = c43Finish 3 21 5 true (summarizeTail spec43.st0) (c43MulOp (21 * lenK 3 5 + 1) (c43Mask (21 * lenK 3 5 + 1) s43_2345_od_b4_v) (c43Mask (21 * lenK 3 5 + 1) s43_2345_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_2345_od_s5_eq : PLift (s43_2345_od_s5_v = c43Finish 3 21 5 true (summarizeTail spec43.st0) (c43MulOp (21 * lenK 3 5 + 1) (c43Mask (21 * lenK 3 5 + 1) s43_2345_od_b4_v) (c43Mask (21 * lenK 3 5 + 1) s43_2345_od_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd43_2345_od : L3 := [[2] :: s43_2345_od_s2_v, [3] :: s43_2345_od_s3_v, [4] :: s43_2345_od_s4_v, [5] :: s43_2345_od_s5_v]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec43 (rowsForMod 1) 4 16 [6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s43_67_eq : PLift (s43_67_v = runBatchTail spec43 (rowsForMod 1) 4 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd43_67 : L3 := s43_67_v

end
end Certs
end F260
