import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod35B
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod39B

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_45_2_20_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec45 (rowsForMod 7) 2 20 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_45_2_20_eq : PLift (h1_45_2_20_v = buildAllH1Fast spec45 (rowsForMod 7) 2 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec45 h1_45_2_20_v 2 20 [2, 3, 4] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_234_ev_eq : PLift (s45_234_ev_v = runC2TailHalfH1 spec45 h1_45_2_20_v 2 20 [2, 3, 4] false true) := ⟨by decide +kernel⟩

noncomputable def sd45_234_ev : L3 := s45_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec45 h1_45_2_20_v 2 20 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_234_od_eq : PLift (s45_234_od_v = runC2TailHalfH1 spec45 h1_45_2_20_v 2 20 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd45_234_od : L3 := s45_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec45 (rowsForMod 7) 3 18 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s45_567_eq : PLift (s45_567_v = runBatchTail spec45 (rowsForMod 7) 3 18 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd45_567 : L3 := s45_567_v

end
end Certs
end A524
