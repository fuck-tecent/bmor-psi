import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Od

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_1_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec23 (rowsForMod 6) 1 16 [] true => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_1_eq : PLift (s23_1_v = runBatchTail spec23 (rowsForMod 6) 1 16 [] true) := ⟨by decide +kernel⟩

noncomputable def sd23_1 : L3 := s23_1_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_b1_v : Nat × List Nat := by guard_target = (fun _ : ?v = c11Fwd spec23 (rowsForMod 6) 2 20 2 false => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_b1_eq : PLift (s23_234_ev_b1_v = c11Fwd spec23 (rowsForMod 6) 2 20 2 false) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_b2_v : Nat × List Nat := by guard_target = (fun _ : ?v = c11SqOp (20 * lenK 2 2 + 1) s23_234_ev_b1_v => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_b2_eq : PLift (s23_234_ev_b2_v = c11SqOp (20 * lenK 2 2 + 1) s23_234_ev_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 2 false (summarizeTail spec23.st0) s23_234_ev_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s2_eq : PLift (s23_234_ev_s2_v = c11Finish 2 20 2 false (summarizeTail spec23.st0) s23_234_ev_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 3 false (summarizeTail spec23.st0) (c11MulOp (20 * lenK 2 3 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b2_v) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s3_eq : PLift (s23_234_ev_s3_v = c11Finish 2 20 3 false (summarizeTail spec23.st0) (c11MulOp (20 * lenK 2 3 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b2_v) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b1_v))) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = c11Finish 2 20 4 false (summarizeTail spec23.st0) (c11SqOp (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b2_v))) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s23_234_ev_s4_eq : PLift (s23_234_ev_s4_v = c11Finish 2 20 4 false (summarizeTail spec23.st0) (c11SqOp (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 4 + 1) (c11Mask (20 * lenK 2 3 + 1) s23_234_ev_b2_v)))) := ⟨by decide +kernel⟩

noncomputable def sd23_234_ev : L3 := [[2] :: s23_234_ev_s2_v, [3] :: s23_234_ev_s3_v, [4] :: s23_234_ev_s4_v]

end
end Certs
end F260
