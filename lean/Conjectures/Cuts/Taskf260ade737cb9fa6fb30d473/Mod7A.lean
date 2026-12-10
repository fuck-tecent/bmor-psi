import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_7_0_17_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec7 (rowsForMod 11) 0 17 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_7_0_17_eq : PLift (h1_7_0_17_v = buildAllH1Fast spec7 (rowsForMod 11) 0 17) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_7_0_18_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec7 (rowsForMod 11) 0 18 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_7_0_18_eq : PLift (h1_7_0_18_v = buildAllH1Fast spec7 (rowsForMod 11) 0 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_2_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec7 h1_7_0_17_v 0 17 [2] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_2_ev_eq : PLift (s7_2_ev_v = runC2TailHalfH1 spec7 h1_7_0_17_v 0 17 [2] false true) := ⟨by decide +kernel⟩

noncomputable def sd7_2_ev : L3 := s7_2_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_2_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec7 h1_7_0_17_v 0 17 [2] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_2_od_eq : PLift (s7_2_od_v = runC2TailHalfH1 spec7 h1_7_0_17_v 0 17 [2] true false) := ⟨by decide +kernel⟩

noncomputable def sd7_2_od : L3 := s7_2_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_34_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec7 h1_7_0_18_v 0 18 [3, 4] false false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_34_ev_eq : PLift (s7_34_ev_v = runC2TailHalfH1 spec7 h1_7_0_18_v 0 18 [3, 4] false false) := ⟨by decide +kernel⟩

noncomputable def sd7_34_ev : L3 := s7_34_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_34_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec7 h1_7_0_18_v 0 18 [3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_34_od_eq : PLift (s7_34_od_v = runC2TailHalfH1 spec7 h1_7_0_18_v 0 18 [3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd7_34_od : L3 := s7_34_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec7 (rowsForMod 11) 2 17 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s7_567_eq : PLift (s7_567_v = runBatchTail spec7 (rowsForMod 11) 2 17 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd7_567 : L3 := s7_567_v

end
end Certs
end F260
