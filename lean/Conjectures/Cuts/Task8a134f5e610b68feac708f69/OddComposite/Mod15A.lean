import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod45B
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod21B

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod15A at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_15_0_18_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec15 (rowsForMod 9) 0 18 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_15_0_18_eq : PLift (h1_15_0_18_v = buildAllH1Fast spec15 (rowsForMod 9) 0 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_23_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec15 h1_15_0_18_v 0 18 [2, 3] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_23_ev_eq : PLift (s15_23_ev_v = runC2TailHalfH1 spec15 h1_15_0_18_v 0 18 [2, 3] false true) := ⟨by decide +kernel⟩

noncomputable def sd15_23_ev : L3 := s15_23_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_23_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec15 h1_15_0_18_v 0 18 [2, 3] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_23_od_eq : PLift (s15_23_od_v = runC2TailHalfH1 spec15 h1_15_0_18_v 0 18 [2, 3] true false) := ⟨by decide +kernel⟩

noncomputable def sd15_23_od : L3 := s15_23_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_4_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec15 (rowsForMod 9) 1 18 [4] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_4_eq : PLift (s15_4_v = runBatchTail spec15 (rowsForMod 9) 1 18 [4] false) := ⟨by decide +kernel⟩

noncomputable def sd15_4 : L3 := s15_4_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec15 (rowsForMod 9) 2 17 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s15_567_eq : PLift (s15_567_v = runBatchTail spec15 (rowsForMod 9) 2 17 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd15_567 : L3 := s15_567_v

end
end Certs
end EvenEightA524
