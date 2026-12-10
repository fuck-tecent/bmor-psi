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
noncomputable def s47_234_ev_b1_v : Nat × List Nat := by guard_target = (fun _ : ?v = c23Fwd spec47 (rowsForMod 0) 3 21 2 false => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_b1_eq : PLift (s47_234_ev_b1_v = c23Fwd spec47 (rowsForMod 0) 3 21 2 false) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_b2_v : Nat × List Nat := by guard_target = (fun _ : ?v = c23SqOp (21 * lenK 3 2 + 1) s47_234_ev_b1_v => Nat × List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_b2_eq : PLift (s47_234_ev_b2_v = c23SqOp (21 * lenK 3 2 + 1) s47_234_ev_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = c23Finish 3 21 2 false (summarizeTail spec47.st0) s47_234_ev_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s2_eq : PLift (s47_234_ev_s2_v = c23Finish 3 21 2 false (summarizeTail spec47.st0) s47_234_ev_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = c23Finish 3 21 3 false (summarizeTail spec47.st0) (c23MulOp (21 * lenK 3 3 + 1) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b2_v) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s3_eq : PLift (s47_234_ev_s3_v = c23Finish 3 21 3 false (summarizeTail spec47.st0) (c23MulOp (21 * lenK 3 3 + 1) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b2_v) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b1_v))) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = c23Finish 3 21 4 false (summarizeTail spec47.st0) (c23SqOp (21 * lenK 3 4 + 1) (c23Mask (21 * lenK 3 4 + 1) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b2_v))) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s47_234_ev_s4_eq : PLift (s47_234_ev_s4_v = c23Finish 3 21 4 false (summarizeTail spec47.st0) (c23SqOp (21 * lenK 3 4 + 1) (c23Mask (21 * lenK 3 4 + 1) (c23Mask (21 * lenK 3 3 + 1) s47_234_ev_b2_v)))) := ⟨by decide +kernel⟩

noncomputable def sd47_234_ev : L3 := [[2] :: s47_234_ev_s2_v, [3] :: s47_234_ev_s3_v, [4] :: s47_234_ev_s4_v]

end
end Certs
end F260
