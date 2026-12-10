import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3B

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k4_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 2 4 f3_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k4_eq : PLift (f3_k4_v = (evalFineKFast 2 4 f3_rows).map encLS) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_c1567_v : List (List (List Nat)) := by guard_target = (fun _ : ?v = evalFineCoarse1567Fast 2 f3_rows => List (List (List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_c1567_eq : PLift (f3_c1567_v = evalFineCoarse1567Fast 2 f3_rows) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcsF2_v : Option (List KnotChunk) := by guard_target = (fun _ : ?v = buildKnotChunks 2 => Option (List KnotChunk)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcsF2_eq : PLift (kcsF2_v = buildKnotChunks 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
noncomputable def kcsF2_some : PLift (kcsF2_v.isSome = true) := ⟨by decide +kernel⟩
theorem hKcs2_eq : buildKnotChunks (fineSpec 2).st0 = some (kcsF2_v.getD []) := by
  have hs := kcsF2_some.down
  change buildKnotChunks 2 = _
  cases hv : kcsF2_v with
  | none => simp [hv] at hs
  | some xs => simpa [hv] using kcsF2_eq.down.symm

end
end Certs
end F260
