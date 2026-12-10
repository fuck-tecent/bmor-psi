import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A3

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_41_2_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec41 (rowsForMod 2) 2 19 => List Nat) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_41_2_19_eq : PLift (h1_41_2_19_v = buildAllH1Fast spec41 (rowsForMod 2) 2 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_1_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec41 (rowsForMod 2) 2 16 [] true => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_1_eq : PLift (s41_1_v = runBatchTail spec41 (rowsForMod 2) 2 16 [] true) := ⟨by decide +kernel⟩

noncomputable def sd41_1 : L3 := s41_1_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_2_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec41 h1_41_2_19_v 2 19 [2] false false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_2_ev_eq : PLift (s41_2_ev_v = runC2TailHalfH1 spec41 h1_41_2_19_v 2 19 [2] false false) := ⟨by decide +kernel⟩

noncomputable def sd41_2_ev : L3 := s41_2_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_2_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec41 h1_41_2_19_v 2 19 [2] true false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_2_od_eq : PLift (s41_2_od_v = runC2TailHalfH1 spec41 h1_41_2_19_v 2 19 [2] true false) := ⟨by decide +kernel⟩

noncomputable def sd41_2_od : L3 := s41_2_od_v

end
end Certs
end F260
