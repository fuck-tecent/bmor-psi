import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod15A

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_9_0_18_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec9 (rowsForMod 10) 0 18 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_9_0_18_eq : PLift (h1_9_0_18_v = buildAllH1Fast spec9 (rowsForMod 10) 0 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec9 h1_9_0_18_v 0 18 [2, 3, 4] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_234_ev_eq : PLift (s9_234_ev_v = runC2TailHalfH1 spec9 h1_9_0_18_v 0 18 [2, 3, 4] false true) := ⟨by decide +kernel⟩

noncomputable def sd9_234_ev : L3 := s9_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec9 h1_9_0_18_v 0 18 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_234_od_eq : PLift (s9_234_od_v = runC2TailHalfH1 spec9 h1_9_0_18_v 0 18 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd9_234_od : L3 := s9_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec9 (rowsForMod 10) 1 17 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s9_567_eq : PLift (s9_567_v = runBatchTail spec9 (rowsForMod 10) 1 17 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd9_567 : L3 := s9_567_v

end
end Certs
end A524
