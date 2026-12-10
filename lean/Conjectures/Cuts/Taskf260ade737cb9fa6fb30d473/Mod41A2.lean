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
noncomputable def h1_41_3_21_v : List Nat := by guard_target = (fun _ : ?v = buildAllH1Fast spec41 (rowsForMod 2) 3 21 => List Nat) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def h1_41_3_21_eq : PLift (h1_41_3_21_v = buildAllH1Fast spec41 (rowsForMod 2) 3 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_b1_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfFwd (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 20 3 21 3 false h1_41_3_21_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_b1_eq : PLift (s41_34_ev_b1_v = hfFwd (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 20 3 21 3 false h1_41_3_21_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_b2_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfSq (famC4 (famPrimeCyc 5)) 3 21 3 s41_34_ev_b1_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_b2_eq : PLift (s41_34_ev_b2_v = hfSq (famC4 (famPrimeCyc 5)) 3 21 3 s41_34_ev_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 3 false (summarizeTail spec41.st0) (hfMul (famC4 (famPrimeCyc 5)) 3 21 3 s41_34_ev_b2_v s41_34_ev_b1_v) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_s3_eq : PLift (s41_34_ev_s3_v = hfFinish (famC4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 3 false (summarizeTail spec41.st0) (hfMul (famC4 (famPrimeCyc 5)) 3 21 3 s41_34_ev_b2_v s41_34_ev_b1_v)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famC4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 4 false (summarizeTail spec41.st0) (hfSq (famC4 (famPrimeCyc 5)) 3 21 4 (hfMask (famC4 (famPrimeCyc 5)) 3 21 4 s41_34_ev_b2_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_ev_s4_eq : PLift (s41_34_ev_s4_v = hfFinish (famC4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 4 false (summarizeTail spec41.st0) (hfSq (famC4 (famPrimeCyc 5)) 3 21 4 (hfMask (famC4 (famPrimeCyc 5)) 3 21 4 s41_34_ev_b2_v))) := ⟨by decide +kernel⟩

noncomputable def sd41_34_ev : L3 := [[3] :: s41_34_ev_s3_v, [4] :: s41_34_ev_s4_v]

end
end Certs
end F260
