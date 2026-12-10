import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod13A

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k4_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 1 4 f5_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k4_eq : PLift (f5_k4_v = (evalFineKFast 1 4 f5_rows).map encLS) := ⟨by decide +kernel⟩



set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_c1567_v : List (List (List Nat)) := by guard_target = (fun _ : ?v = evalFineCoarse1567Fast 1 f5_rows => List (List (List Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_c1567_eq : PLift (f5_c1567_v = evalFineCoarse1567Fast 1 f5_rows) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcsF4_v : Option (List KnotChunk) := by guard_target = (fun _ : ?v = buildKnotChunks 4 => Option (List KnotChunk)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcsF4_eq : PLift (kcsF4_v = buildKnotChunks 4) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
noncomputable def kcsF4_some : PLift (kcsF4_v.isSome = true) := ⟨by decide +kernel⟩
theorem hKcs4_eq : buildKnotChunks (fineSpec 1).st0 = some (kcsF4_v.getD []) := by
  have hs := kcsF4_some.down
  change buildKnotChunks 4 = _
  cases hv : kcsF4_v with
  | none => simp [hv] at hs
  | some xs => simpa [hv] using kcsF4_eq.down.symm

end
end Certs
end F260
