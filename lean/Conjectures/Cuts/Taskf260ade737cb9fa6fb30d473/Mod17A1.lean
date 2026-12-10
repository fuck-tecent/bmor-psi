import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Ev

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_1_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec17 (rowsForMod 8) 1 16 [] true => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_1_eq : PLift (s17_1_v = runBatchTail spec17 (rowsForMod 8) 1 16 [] true) := ⟨by decide +kernel⟩

noncomputable def sd17_1 : L3 := s17_1_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_b1_v : C16St := by guard_target = (fun _ : ?v = c16Fwd spec17 (rowsForMod 8) 1 18 => C16St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_b1_eq : PLift (s17_23_b1_v = c16Fwd spec17 (rowsForMod 8) 1 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_b2_v : C16St := by guard_target = (fun _ : ?v = c16SqOp (18 * lenK 1 2 + 4) s17_23_b1_v => C16St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_b2_eq : PLift (s17_23_b2_v = c16SqOp (18 * lenK 1 2 + 4) s17_23_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = c16Finish 1 18 2 (summarizeTail spec17.st0) s17_23_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_s2_eq : PLift (s17_23_s2_v = c16Finish 1 18 2 (summarizeTail spec17.st0) s17_23_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = c16Finish 1 18 3 (summarizeTail spec17.st0) (c16MulOp (18 * lenK 1 3 + 4) (c16Mask (18 * lenK 1 3 + 4) s17_23_b2_v) (c16Mask (18 * lenK 1 3 + 4) s17_23_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_23_s3_eq : PLift (s17_23_s3_v = c16Finish 1 18 3 (summarizeTail spec17.st0) (c16MulOp (18 * lenK 1 3 + 4) (c16Mask (18 * lenK 1 3 + 4) s17_23_b2_v) (c16Mask (18 * lenK 1 3 + 4) s17_23_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd17_23 : L3 := [[2] :: s17_23_s2_v, [3] :: s17_23_s3_v]

end
end Certs
end F260
