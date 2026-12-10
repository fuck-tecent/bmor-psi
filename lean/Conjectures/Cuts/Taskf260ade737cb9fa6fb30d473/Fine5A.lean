import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A1

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_0 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fC0 1 32) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_0q : PLift (f5_0 = fC0 1 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_1 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 32 f5_0) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_1q : PLift (f5_1 = fCS 1 32 32 f5_0) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_2 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 64 f5_1) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_2q : PLift (f5_2 = fCS 1 32 64 f5_1) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_3 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 96 f5_2) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_3q : PLift (f5_3 = fCS 1 32 96 f5_2) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_4 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 128 f5_3) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_4q : PLift (f5_4 = fCS 1 32 128 f5_3) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_5 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 160 f5_4) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_5q : PLift (f5_5 = fCS 1 32 160 f5_4) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_6 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 192 f5_5) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_6q : PLift (f5_6 = fCS 1 32 192 f5_5) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_7 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 224 f5_6) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_7q : PLift (f5_7 = fCS 1 32 224 f5_6) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_8 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 256 f5_7) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_8q : PLift (f5_8 = fCS 1 32 256 f5_7) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_9 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 288 f5_8) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_9q : PLift (f5_9 = fCS 1 32 288 f5_8) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_10 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 320 f5_9) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_10q : PLift (f5_10 = fCS 1 32 320 f5_9) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_11 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 352 f5_10) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_11q : PLift (f5_11 = fCS 1 32 352 f5_10) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_12 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 32 384 f5_11) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_12q : PLift (f5_12 = fCS 1 32 384 f5_11) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_13 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 416 f5_12) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_13q : PLift (f5_13 = fCS 1 8 416 f5_12) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_14 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 424 f5_13) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_14q : PLift (f5_14 = fCS 1 8 424 f5_13) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_15 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 432 f5_14) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_15q : PLift (f5_15 = fCS 1 8 432 f5_14) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_16 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 440 f5_15) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_16q : PLift (f5_16 = fCS 1 8 440 f5_15) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_17 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 448 f5_16) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_17q : PLift (f5_17 = fCS 1 8 448 f5_16) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_18 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 8 456 f5_17) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_18q : PLift (f5_18 = fCS 1 8 456 f5_17) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_19 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 1 4 464 f5_18) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_19q : PLift (f5_19 = fCS 1 4 464 f5_18) := ⟨by decide +kernel⟩

open F260.Fine35 in



noncomputable def f5_rows : List Nat := (((((((((((((((((((fCR f5_0 ++ fCR f5_1) ++ fCR f5_2) ++ fCR f5_3) ++ fCR f5_4) ++ fCR f5_5) ++ fCR f5_6) ++ fCR f5_7) ++ fCR f5_8) ++ fCR f5_9) ++ fCR f5_10) ++ fCR f5_11) ++ fCR f5_12) ++ fCR f5_13) ++ fCR f5_14) ++ fCR f5_15) ++ fCR f5_16) ++ fCR f5_17) ++ fCR f5_18) ++ fCR f5_19)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f5_some : PLift ((((((((((((((((((((f5_0.isSome && f5_1.isSome) && f5_2.isSome) && f5_3.isSome) && f5_4.isSome) && f5_5.isSome) && f5_6.isSome) && f5_7.isSome) && f5_8.isSome) && f5_9.isSome) && f5_10.isSome) && f5_11.isSome) && f5_12.isSome) && f5_13.isSome) && f5_14.isSome) && f5_15.isSome) && f5_16.isSome) && f5_17.isSome) && f5_18.isSome) && f5_19.isSome) = true) := ⟨by decide +kernel⟩

end
end Certs
end F260
