import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_0 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fC0 2 32) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_0q : PLift (f3_0 = fC0 2 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_1 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 32 f3_0) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_1q : PLift (f3_1 = fCS 2 32 32 f3_0) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_2 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 64 f3_1) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_2q : PLift (f3_2 = fCS 2 32 64 f3_1) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_3 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 96 f3_2) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_3q : PLift (f3_3 = fCS 2 32 96 f3_2) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_4 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 128 f3_3) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_4q : PLift (f3_4 = fCS 2 32 128 f3_3) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_5 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 160 f3_4) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_5q : PLift (f3_5 = fCS 2 32 160 f3_4) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_6 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 192 f3_5) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_6q : PLift (f3_6 = fCS 2 32 192 f3_5) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_7 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 224 f3_6) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_7q : PLift (f3_7 = fCS 2 32 224 f3_6) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_8 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 256 f3_7) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_8q : PLift (f3_8 = fCS 2 32 256 f3_7) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_9 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 288 f3_8) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_9q : PLift (f3_9 = fCS 2 32 288 f3_8) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_10 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 320 f3_9) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_10q : PLift (f3_10 = fCS 2 32 320 f3_9) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_11 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 352 f3_10) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_11q : PLift (f3_11 = fCS 2 32 352 f3_10) := ⟨by decide +kernel⟩


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_12 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 384 f3_11) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_12q : PLift (f3_12 = fCS 2 32 384 f3_11) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_13 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 416 f3_12) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_13q : PLift (f3_13 = fCS 2 32 416 f3_12) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_14 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 448 f3_13) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_14q : PLift (f3_14 = fCS 2 32 448 f3_13) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_15 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 480 f3_14) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_15q : PLift (f3_15 = fCS 2 32 480 f3_14) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_16 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 512 f3_15) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_16q : PLift (f3_16 = fCS 2 32 512 f3_15) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_17 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 544 f3_16) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_17q : PLift (f3_17 = fCS 2 32 544 f3_16) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_18 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 576 f3_17) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_18q : PLift (f3_18 = fCS 2 32 576 f3_17) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_19 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 608 f3_18) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_19q : PLift (f3_19 = fCS 2 32 608 f3_18) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_20 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 640 f3_19) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_20q : PLift (f3_20 = fCS 2 32 640 f3_19) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_21 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 672 f3_20) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_21q : PLift (f3_21 = fCS 2 32 672 f3_20) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_22 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 704 f3_21) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_22q : PLift (f3_22 = fCS 2 32 704 f3_21) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_23 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 736 f3_22) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_23q : PLift (f3_23 = fCS 2 32 736 f3_22) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_24 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 768 f3_23) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_24q : PLift (f3_24 = fCS 2 32 768 f3_23) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_25 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 800 f3_24) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_25q : PLift (f3_25 = fCS 2 32 800 f3_24) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_26 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 32 832 f3_25) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_26q : PLift (f3_26 = fCS 2 32 832 f3_25) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_27 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 28 864 f3_26) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_27q : PLift (f3_27 = fCS 2 28 864 f3_26) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_28 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 8 892 f3_27) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_28q : PLift (f3_28 = fCS 2 8 892 f3_27) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_29 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 8 900 f3_28) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_29q : PLift (f3_29 = fCS 2 8 900 f3_28) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_30 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 8 908 f3_29) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_30q : PLift (f3_30 = fCS 2 8 908 f3_29) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_31 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 8 916 f3_30) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_31q : PLift (f3_31 = fCS 2 8 916 f3_30) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_32 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 8 924 f3_31) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_32q : PLift (f3_32 = fCS 2 8 924 f3_31) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_33 : FCOpt := by guard_target = (fun (_ : ∃ r : FCOpt, r = fCS 2 3 932 f3_32) => FCOpt) (by refine ⟨?r, ?h1⟩; case h1 => reduce; rfl); exact ?r
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_33q : PLift (f3_33 = fCS 2 3 932 f3_32) := ⟨by decide +kernel⟩

noncomputable def f3_rows : List Nat := (((((((((((((((((((((((((((((((((fCR f3_0 ++ fCR f3_1) ++ fCR f3_2) ++ fCR f3_3) ++ fCR f3_4) ++ fCR f3_5) ++ fCR f3_6) ++ fCR f3_7) ++ fCR f3_8) ++ fCR f3_9) ++ fCR f3_10) ++ fCR f3_11) ++ fCR f3_12) ++ fCR f3_13) ++ fCR f3_14) ++ fCR f3_15) ++ fCR f3_16) ++ fCR f3_17) ++ fCR f3_18) ++ fCR f3_19) ++ fCR f3_20) ++ fCR f3_21) ++ fCR f3_22) ++ fCR f3_23) ++ fCR f3_24) ++ fCR f3_25) ++ fCR f3_26) ++ fCR f3_27) ++ fCR f3_28) ++ fCR f3_29) ++ fCR f3_30) ++ fCR f3_31) ++ fCR f3_32) ++ fCR f3_33)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def f3_some : PLift ((((((((((((((((((((((((((((((((((f3_0.isSome && f3_1.isSome) && f3_2.isSome) && f3_3.isSome) && f3_4.isSome) && f3_5.isSome) && f3_6.isSome) && f3_7.isSome) && f3_8.isSome) && f3_9.isSome) && f3_10.isSome) && f3_11.isSome) && f3_12.isSome) && f3_13.isSome) && f3_14.isSome) && f3_15.isSome) && f3_16.isSome) && f3_17.isSome) && f3_18.isSome) && f3_19.isSome) && f3_20.isSome) && f3_21.isSome) && f3_22.isSome) && f3_23.isSome) && f3_24.isSome) && f3_25.isSome) && f3_26.isSome) && f3_27.isSome) && f3_28.isSome) && f3_29.isSome) && f3_30.isSome) && f3_31.isSome) && f3_32.isSome) && f3_33.isSome) = true) := ⟨by decide +kernel⟩

end
end Certs
end F260
