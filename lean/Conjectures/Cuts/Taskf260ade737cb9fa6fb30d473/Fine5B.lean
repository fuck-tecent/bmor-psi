import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Od

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k2_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 1 2 f5_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k2_eq : PLift (f5_k2_v = (evalFineKFast 1 2 f5_rows).map encLS) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k3_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 1 3 f5_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_k3_eq : PLift (f5_k3_v = (evalFineKFast 1 3 f5_rows).map encLS) := ⟨by decide +kernel⟩

end
end Certs
end F260
