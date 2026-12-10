import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod45A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod33A at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_33_2_20_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec33 (rowsForMod 4) 2 20 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_33_2_20_eq : PLift (h1_33_2_20_v = buildAllH1Fast spec33 (rowsForMod 4) 2 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec33 h1_33_2_20_v 2 20 [2, 3, 4] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_234_ev_eq : PLift (s33_234_ev_v = runC2TailHalfH1 spec33 h1_33_2_20_v 2 20 [2, 3, 4] false true) := ⟨by decide +kernel⟩

noncomputable def sd33_234_ev : L3 := s33_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec33 h1_33_2_20_v 2 20 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_234_od_eq : PLift (s33_234_od_v = runC2TailHalfH1 spec33 h1_33_2_20_v 2 20 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd33_234_od : L3 := s33_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec33 (rowsForMod 4) 3 18 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s33_567_eq : PLift (s33_567_v = runBatchTail spec33 (rowsForMod 4) 3 18 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd33_567 : L3 := s33_567_v

end
end Certs
end EvenEightA524
