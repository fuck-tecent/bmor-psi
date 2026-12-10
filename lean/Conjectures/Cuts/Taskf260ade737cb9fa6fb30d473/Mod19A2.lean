import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_b1_v : C9St := by guard_target = (fun _ : ?v = hfFwd famC9 id 9 1 19 2 true h1_19_23_ev_v => C9St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_b1_eq : PLift (s19_23_od_b1_v = hfFwd famC9 id 9 1 19 2 true h1_19_23_ev_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_b2_v : C9St := by guard_target = (fun _ : ?v = hfSq famC9 1 19 2 s19_23_od_b1_v => C9St) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_b2_eq : PLift (s19_23_od_b2_v = hfSq famC9 1 19 2 s19_23_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish famC9 id 9 1 19 2 true (summarizeTail spec19.st0) s19_23_od_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_s2_eq : PLift (s19_23_od_s2_v = hfFinish famC9 id 9 1 19 2 true (summarizeTail spec19.st0) s19_23_od_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish famC9 id 9 1 19 3 true (summarizeTail spec19.st0) (hfMul famC9 1 19 3 (hfMask famC9 1 19 3 s19_23_od_b2_v) (hfMask famC9 1 19 3 s19_23_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_23_od_s3_eq : PLift (s19_23_od_s3_v = hfFinish famC9 id 9 1 19 3 true (summarizeTail spec19.st0) (hfMul famC9 1 19 3 (hfMask famC9 1 19 3 s19_23_od_b2_v) (hfMask famC9 1 19 3 s19_23_od_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd19_23_od : L3 := [[2] :: s19_23_od_s2_v, [3] :: s19_23_od_s3_v]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_19_2_20_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec19 (rowsForMod 7) 2 20 => List Nat) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_19_2_20_eq : PLift (h1_19_2_20_v = buildAllH1Fast spec19 (rowsForMod 7) 2 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_4_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec19 h1_19_2_20_v 2 20 [4] false false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_4_ev_eq : PLift (s19_4_ev_v = runC2TailHalfH1 spec19 h1_19_2_20_v 2 20 [4] false false) := ⟨by decide +kernel⟩

noncomputable def sd19_4_ev : L3 := s19_4_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_4_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec19 h1_19_2_20_v 2 20 [4] true false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_4_od_eq : PLift (s19_4_od_v = runC2TailHalfH1 spec19 h1_19_2_20_v 2 20 [4] true false) := ⟨by decide +kernel⟩

noncomputable def sd19_4_od : L3 := s19_4_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec19 (rowsForMod 7) 4 19 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s19_567_eq : PLift (s19_567_v = runBatchTail spec19 (rowsForMod 7) 4 19 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd19_567 : L3 := s19_567_v

end
end Certs
end F260
