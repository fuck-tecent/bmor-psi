import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3CD

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_b1_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfFwd (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 15 2 20 2 true h1_31_23_ev_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_b1_eq : PLift (s31_23_od_b1_v = hfFwd (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 15 2 20 2 true h1_31_23_ev_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_b2_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfSq (famC3 (famPrimeCyc 5)) 2 20 2 s31_23_od_b1_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_b2_eq : PLift (s31_23_od_b2_v = hfSq (famC3 (famPrimeCyc 5)) 2 20 2 s31_23_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 2 true (summarizeTail spec31.st0) s31_23_od_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_s2_eq : PLift (s31_23_od_s2_v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 2 true (summarizeTail spec31.st0) s31_23_od_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 3 true (summarizeTail spec31.st0) (hfMul (famC3 (famPrimeCyc 5)) 2 20 3 (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_od_b2_v) (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_od_s3_eq : PLift (s31_23_od_s3_v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 3 true (summarizeTail spec31.st0) (hfMul (famC3 (famPrimeCyc 5)) 2 20 3 (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_od_b2_v) (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_od_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd31_23_od : L3 := [[2] :: s31_23_od_s2_v, [3] :: s31_23_od_s3_v]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_31_3_21_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec31 (rowsForMod 4) 3 21 => List Nat) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_31_3_21_eq : PLift (h1_31_3_21_v = buildAllH1Fast spec31 (rowsForMod 4) 3 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_45_ev_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec31 h1_31_3_21_v 3 21 [4, 5] false false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_45_ev_eq : PLift (s31_45_ev_v = runC2TailHalfH1 spec31 h1_31_3_21_v 3 21 [4, 5] false false) := ⟨by decide +kernel⟩

noncomputable def sd31_45_ev : L3 := s31_45_ev_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_45_od_v : L3 := by guard_target = (fun _ : ?v = runC2TailHalfH1 spec31 h1_31_3_21_v 3 21 [4, 5] true false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_45_od_eq : PLift (s31_45_od_v = runC2TailHalfH1 spec31 h1_31_3_21_v 3 21 [4, 5] true false) := ⟨by decide +kernel⟩

noncomputable def sd31_45_od : L3 := s31_45_od_v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_67_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec31 (rowsForMod 4) 4 16 [6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_67_eq : PLift (s31_67_v = runBatchTail spec31 (rowsForMod 4) 4 16 [6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd31_67 : L3 := s31_67_v

end
end Certs
end F260
