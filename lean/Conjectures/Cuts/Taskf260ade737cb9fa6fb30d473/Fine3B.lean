import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Ev

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k2_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 2 2 f3_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k2_eq : PLift (f3_k2_v = (evalFineKFast 2 2 f3_rows).map encLS) := ⟨by decide +kernel⟩



set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k3_v : List (Nat × Nat × Nat × Nat × Nat × List Nat) := by guard_target = (fun _ : ?v = (evalFineKFast 2 3 f3_rows).map encLS => List (Nat × Nat × Nat × Nat × Nat × List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_k3_eq : PLift (f3_k3_v = (evalFineKFast 2 3 f3_rows).map encLS) := ⟨by decide +kernel⟩

end
end Certs
end F260
