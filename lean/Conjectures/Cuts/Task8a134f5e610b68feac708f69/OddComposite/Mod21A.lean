import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod25B
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod33A

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Mod21A at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section
namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream EvenEightA524Rows Comp CompSlice
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_21_1_19_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec21 (rowsForMod 8) 1 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_21_1_19_eq : PLift (h1_21_1_19_v = buildAllH1Fast spec21 (rowsForMod 8) 1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_234_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec21 h1_21_1_19_v 1 19 [2, 3, 4] false true => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_234_ev_eq : PLift (s21_234_ev_v = runC2TailHalfH1 spec21 h1_21_1_19_v 1 19 [2, 3, 4] false true) := ⟨by decide +kernel⟩

noncomputable def sd21_234_ev : L3 := s21_234_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_234_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec21 h1_21_1_19_v 1 19 [2, 3, 4] true false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_234_od_eq : PLift (s21_234_od_v = runC2TailHalfH1 spec21 h1_21_1_19_v 1 19 [2, 3, 4] true false) := ⟨by decide +kernel⟩

noncomputable def sd21_234_od : L3 := s21_234_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec21 (rowsForMod 8) 3 18 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s21_567_eq : PLift (s21_567_v = runBatchTail spec21 (rowsForMod 8) 3 18 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd21_567 : L3 := s21_567_v

end
end Certs
end EvenEightA524
