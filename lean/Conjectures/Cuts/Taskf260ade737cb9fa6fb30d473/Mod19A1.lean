import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3CD

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_19_23_ev_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec19 (rowsForMod 7) 1 19 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_19_23_ev_eq : PLift (h1_19_23_ev_v = buildAllH1Fast spec19 (rowsForMod 7) 1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s1_v : List (List Nat) := by guard_target = (fun _ : ?v = h1_19_23_ev_v.map (summarizeTail spec19.st0 1 1 19) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s1_eq : PLift (s19_23_ev_s1_v = h1_19_23_ev_v.map (summarizeTail spec19.st0 1 1 19)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_b1_v : C9St := by guard_target = (fun _ : ?v = hfFwd famC9 id 9 1 19 2 false h1_19_23_ev_v => C9St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_b1_eq : PLift (s19_23_ev_b1_v = hfFwd famC9 id 9 1 19 2 false h1_19_23_ev_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_b2_v : C9St := by guard_target = (fun _ : ?v = hfSq famC9 1 19 2 s19_23_ev_b1_v => C9St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_b2_eq : PLift (s19_23_ev_b2_v = hfSq famC9 1 19 2 s19_23_ev_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish famC9 id 9 1 19 2 false (summarizeTail spec19.st0) s19_23_ev_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s2_eq : PLift (s19_23_ev_s2_v = hfFinish famC9 id 9 1 19 2 false (summarizeTail spec19.st0) s19_23_ev_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish famC9 id 9 1 19 3 false (summarizeTail spec19.st0) (hfMul famC9 1 19 3 (hfMask famC9 1 19 3 s19_23_ev_b2_v) (hfMask famC9 1 19 3 s19_23_ev_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_ev_s3_eq : PLift (s19_23_ev_s3_v = hfFinish famC9 id 9 1 19 3 false (summarizeTail spec19.st0) (hfMul famC9 1 19 3 (hfMask famC9 1 19 3 s19_23_ev_b2_v) (hfMask famC9 1 19 3 s19_23_ev_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd19_23_ev : L3 := [[1] :: s19_23_ev_s1_v, [2] :: s19_23_ev_s2_v, [3] :: s19_23_ev_s3_v]

end
end Certs
end F260
