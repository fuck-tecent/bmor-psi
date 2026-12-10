import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Rows
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.WheelCert

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_2_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec25 (rowsForMod 3) 2 19 [2] true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_2_eq : PLift (s25_2_v = runBatchTail spec25 (rowsForMod 3) 2 19 [2] true) := ⟨by decide +kernel⟩

noncomputable def sd25_2 : L3 := s25_2_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_3_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec25 (rowsForMod 3) 2 19 [3] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_3_eq : PLift (s25_3_v = runBatchTail spec25 (rowsForMod 3) 2 19 [3] false) := ⟨by decide +kernel⟩

noncomputable def sd25_3 : L3 := s25_3_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_4_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec25 (rowsForMod 3) 2 19 [4] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_4_eq : PLift (s25_4_v = runBatchTail spec25 (rowsForMod 3) 2 19 [4] false) := ⟨by decide +kernel⟩

noncomputable def sd25_4 : L3 := s25_4_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec25 (rowsForMod 3) 3 18 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s25_567_eq : PLift (s25_567_v = runBatchTail spec25 (rowsForMod 3) 3 18 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd25_567 : L3 := s25_567_v

end
end Certs
end A524
