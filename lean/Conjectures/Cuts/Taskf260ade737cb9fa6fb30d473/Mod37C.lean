import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1317B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_37_3_21_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec37 (rowsForMod 3) 3 21 => List Nat) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_37_3_21_eq : PLift (h1_37_3_21_v = buildAllH1Fast spec37 (rowsForMod 3) 3 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_4_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec37 h1_37_3_21_v 3 21 [4] false false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_4_ev_eq : PLift (s37_4_ev_v = runC2TailHalfH1 spec37 h1_37_3_21_v 3 21 [4] false false) := ⟨by decide +kernel⟩

noncomputable def sd37_4_ev : L3 := s37_4_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_4_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec37 h1_37_3_21_v 3 21 [4] true false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_4_od_eq : PLift (s37_4_od_v = runC2TailHalfH1 spec37 h1_37_3_21_v 3 21 [4] true false) := ⟨by decide +kernel⟩

noncomputable def sd37_4_od : L3 := s37_4_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec37 (rowsForMod 3) 4 19 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_567_eq : PLift (s37_567_v = runBatchTail spec37 (rowsForMod 3) 4 19 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd37_567 : L3 := s37_567_v

end
end Certs
end F260
