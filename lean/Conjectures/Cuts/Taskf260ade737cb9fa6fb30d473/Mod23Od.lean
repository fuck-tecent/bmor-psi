import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1931B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_b1_v : Nat × List Nat := by guard_target = (fun _ : ?v = c11Fwd spec23 (rowsForMod 6) 2 20 2 true => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_b1_eq : PLift (s23_234_od_b1_v = c11Fwd spec23 (rowsForMod 6) 2 20 2 true) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_b2_v : Nat × List Nat := by guard_target = (fun _ : ?v = c11SqOp (20 * lenK 2 2 + 1) s23_234_od_b1_v => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_b2_eq : PLift (s23_234_od_b2_v = c11SqOp (20 * lenK 2 2 + 1) s23_234_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 2 true (summarizeTail spec23.st0) s23_234_od_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s2_eq : PLift (s23_234_od_s2_v = c11Finish 2 20 2 true (summarizeTail spec23.st0) s23_234_od_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 3 true (summarizeTail spec23.st0) (c11MulOp (20 * lenK 2 3 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b2_v) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s3_eq : PLift (s23_234_od_s3_v = c11Finish 2 20 3 true (summarizeTail spec23.st0) (c11MulOp (20 * lenK 2 3 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b2_v) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b1_v))) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 4 true (summarizeTail spec23.st0) (c11SqOp (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b2_v))) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_od_s4_eq : PLift (s23_234_od_s4_v = c11Finish 2 20 4 true (summarizeTail spec23.st0) (c11SqOp (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_od_b2_v)))) := ⟨by decide +kernel⟩

noncomputable def sd23_234_od : L3 := [[2] :: s23_234_od_s2_v, [3] :: s23_234_od_s3_v, [4] :: s23_234_od_s4_v]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec23 (rowsForMod 6) 4 19 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_567_eq : PLift (s23_567_v = runBatchTail spec23 (rowsForMod 6) 4 19 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd23_567 : L3 := s23_567_v

end
end Certs
end F260
