import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A1

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_31_23_ev_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec31 (rowsForMod 4) 2 20 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_31_23_ev_eq : PLift (h1_31_23_ev_v = buildAllH1Fast spec31 (rowsForMod 4) 2 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s1_v : List (List Nat) := by guard_target = (fun _ : ?v = h1_31_23_ev_v.map (summarizeTail spec31.st0 1 2 20) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s1_eq : PLift (s31_23_ev_s1_v = h1_31_23_ev_v.map (summarizeTail spec31.st0 1 2 20)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_b1_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfFwd (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 15 2 20 2 false h1_31_23_ev_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_b1_eq : PLift (s31_23_ev_b1_v = hfFwd (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 15 2 20 2 false h1_31_23_ev_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_b2_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfSq (famC3 (famPrimeCyc 5)) 2 20 2 s31_23_ev_b1_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_b2_eq : PLift (s31_23_ev_b2_v = hfSq (famC3 (famPrimeCyc 5)) 2 20 2 s31_23_ev_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 2 false (summarizeTail spec31.st0) s31_23_ev_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s2_eq : PLift (s31_23_ev_s2_v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 2 false (summarizeTail spec31.st0) s31_23_ev_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 3 false (summarizeTail spec31.st0) (hfMul (famC3 (famPrimeCyc 5)) 2 20 3 (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_ev_b2_v) (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_ev_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s31_23_ev_s3_eq : PLift (s31_23_ev_s3_v = hfFinish (famC3 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 15 2 20 3 false (summarizeTail spec31.st0) (hfMul (famC3 (famPrimeCyc 5)) 2 20 3 (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_ev_b2_v) (hfMask (famC3 (famPrimeCyc 5)) 2 20 3 s31_23_ev_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd31_23_ev : L3 := [[1] :: s31_23_ev_s1_v, [2] :: s31_23_ev_s2_v, [3] :: s31_23_ev_s3_v]

end
end Certs
end F260
