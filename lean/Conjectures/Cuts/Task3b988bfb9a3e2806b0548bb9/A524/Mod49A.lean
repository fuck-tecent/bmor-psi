import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod15B
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524.Mod9B

noncomputable section
namespace A524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream A524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_49_3_21_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec49 (rowsForMod 0) 3 21 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_49_3_21_eq : PLift (h1_49_3_21_v = buildAllH1Fast spec49 (rowsForMod 0) 3 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_23_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [2, 3] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_23_ev_eq : PLift (s49_23_ev_v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [2, 3] false false) := ⟨by decide +kernel⟩

noncomputable def sd49_23_ev : L3 := s49_23_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_23_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [2, 3] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s49_23_od_eq : PLift (s49_23_od_v = runC2TailHalfH1 spec49 h1_49_3_21_v 3 21 [2, 3] true false) := ⟨by decide +kernel⟩

noncomputable def sd49_23_od : L3 := s49_23_od_v

end
end Certs
end A524
