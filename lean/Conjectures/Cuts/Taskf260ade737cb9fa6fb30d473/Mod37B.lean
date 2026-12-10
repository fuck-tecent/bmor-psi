import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5C

noncomputable section
namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve FastUnpack PowerEngine Stream F260Rows Comp CompSlice ZModEngine
private abbrev L3 := List (List (List Nat))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_b1_v : (C9St × C9St) := by guard_target = (fun _ : ?v = hfFwd (famI famC9) (fun (v, r) => v * 9 + r) 18 2 20 2 true h1_37_23_ev_v => (C9St × C9St)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_b1_eq : PLift (s37_23_od_b1_v = hfFwd (famI famC9) (fun (v, r) => v * 9 + r) 18 2 20 2 true h1_37_23_ev_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_b2_v : (C9St × C9St) := by guard_target = (fun _ : ?v = hfSq (famI famC9) 2 20 2 s37_23_od_b1_v => (C9St × C9St)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_b2_eq : PLift (s37_23_od_b2_v = hfSq (famI famC9) 2 20 2 s37_23_od_b1_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_s2_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famI famC9) (fun j => (j / 9, j % 9)) 18 2 20 2 true (summarizeTail spec37.st0) s37_23_od_b2_v => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_s2_eq : PLift (s37_23_od_s2_v = hfFinish (famI famC9) (fun j => (j / 9, j % 9)) 18 2 20 2 true (summarizeTail spec37.st0) s37_23_od_b2_v) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_s3_v : List (List Nat) := by guard_target = (fun _ : ?v = hfFinish (famI famC9) (fun j => (j / 9, j % 9)) 18 2 20 3 true (summarizeTail spec37.st0) (hfMul (famI famC9) 2 20 3 (hfMask (famI famC9) 2 20 3 s37_23_od_b2_v) (hfMask (famI famC9) 2 20 3 s37_23_od_b1_v)) => List (List Nat)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s37_23_od_s3_eq : PLift (s37_23_od_s3_v = hfFinish (famI famC9) (fun j => (j / 9, j % 9)) 18 2 20 3 true (summarizeTail spec37.st0) (hfMul (famI famC9) 2 20 3 (hfMask (famI famC9) 2 20 3 s37_23_od_b2_v) (hfMask (famI famC9) 2 20 3 s37_23_od_b1_v))) := ⟨by decide +kernel⟩

noncomputable def sd37_23_od : L3 := [[2] :: s37_23_od_s2_v, [3] :: s37_23_od_s3_v]

end
end Certs
end F260
