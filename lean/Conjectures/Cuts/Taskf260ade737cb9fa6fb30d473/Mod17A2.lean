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
noncomputable def s17_4_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec17 (rowsForMod 8) 2 19 [4] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_4_eq : PLift (s17_4_v = runBatchTail spec17 (rowsForMod 8) 2 19 [4] false) := ⟨by decide +kernel⟩

noncomputable def sd17_4 : L3 := s17_4_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_5_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec17 (rowsForMod 8) 3 18 [5] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_5_eq : PLift (s17_5_v = runBatchTail spec17 (rowsForMod 8) 3 18 [5] false) := ⟨by decide +kernel⟩

noncomputable def sd17_5 : L3 := s17_5_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec17 (rowsForMod 8) 4 16 [6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s17_67_eq : PLift (s17_67_v = runBatchTail spec17 (rowsForMod 8) 4 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd17_67 : L3 := s17_67_v

end
end Certs
end F260
