import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_b1_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfFwd (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 20 3 21 3 true h1_41_3_21_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_b1_eq : PLift (s41_34_od_b1_v = hfFwd (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) 20 3 21 3 true h1_41_3_21_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_b2_v : ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat)) := by guard_target = (fun _ : ?v = hfSq (famNeg4 (famPrimeCyc 5)) 3 21 3 s41_34_od_b1_v => ((Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat) × (Nat × List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_b2_eq : PLift (s41_34_od_b2_v = hfSq (famNeg4 (famPrimeCyc 5)) 3 21 3 s41_34_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famNeg4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 3 true (summarizeTail spec41.st0) (hfMul (famNeg4 (famPrimeCyc 5)) 3 21 3 s41_34_od_b2_v s41_34_od_b1_v) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_s3_eq : PLift (s41_34_od_s3_v = hfFinish (famNeg4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 3 true (summarizeTail spec41.st0) (hfMul (famNeg4 (famPrimeCyc 5)) 3 21 3 s41_34_od_b2_v s41_34_od_b1_v)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_s4_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famNeg4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 4 true (summarizeTail spec41.st0) (hfSq (famNeg4 (famPrimeCyc 5)) 3 21 4 (hfMask (famNeg4 (famPrimeCyc 5)) 3 21 4 s41_34_od_b2_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_34_od_s4_eq : PLift (s41_34_od_s4_v = hfFinish (famNeg4 (famPrimeCyc 5)) (fun j => (j / 5, j % 5)) 20 3 21 4 true (summarizeTail spec41.st0) (hfSq (famNeg4 (famPrimeCyc 5)) 3 21 4 (hfMask (famNeg4 (famPrimeCyc 5)) 3 21 4 s41_34_od_b2_v))) := ⟨by decide +kernel⟩

noncomputable def sd41_34_od : L3 := [[3] :: s41_34_od_s3_v, [4] :: s41_34_od_s4_v]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_567_v : L3 := by guard_target = (fun _ : ?v = runBatchTail spec41 (rowsForMod 2) 4 19 [5, 6, 7] false => L3) (by reduce; rfl); exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s41_567_eq : PLift (s41_567_v = runBatchTail spec41 (rowsForMod 2) 4 19 [5, 6, 7] false) := ⟨by decide +kernel⟩

noncomputable def sd41_567 : L3 := s41_567_v

end
end Certs
end F260
