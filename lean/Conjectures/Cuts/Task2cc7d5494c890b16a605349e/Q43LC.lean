import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LB

namespace PrimeAP.Q43LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 43 := by decide

private theorem divs_cases : ∀ d : Fin 43, d.val ∣ size 43 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 21 ∨ d.val = 42 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 43 1 4 0 1 true (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 43 1 4 0 1 true (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (fun _ => rfl) PrimeAP.Q43LA.d1_k2_ok PrimeAP.Q43LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 43 2 4 0 1 true (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 43 2 4 0 1 true (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (fun _ => rfl) PrimeAP.Q43LA.d2_k2_ok PrimeAP.Q43LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_3_k4 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k4_val : {v : List ℕ // v = mulLayerSlice3 43 3 4 0 2 true (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LA.d3_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k4 : List ℕ := d3_k4_val.val
theorem d3_k4_ok : DivOK3 hm hd_3_k4 4 d3_k4 := by
  have hraw : DivOK3 hm hd_3_k4 4 (mulLayerSlice3 43 3 4 0 2 true (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LA.d3_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_3_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (fun _ => rfl) PrimeAP.Q43LA.d3_k2_ok PrimeAP.Q43LA.d3_k2_ok
  unfold d3_k4
  rw [d3_k4_val.property]
  exact hraw

private theorem hd_6_k4 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k4_val : {v : List ℕ // v = mulLayerSlice3 43 6 4 0 2 true (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LA.d6_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k4 : List ℕ := d6_k4_val.val
theorem d6_k4_ok : DivOK3 hm hd_6_k4 4 d6_k4 := by
  have hraw : DivOK3 hm hd_6_k4 4 (mulLayerSlice3 43 6 4 0 2 true (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LA.d6_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_6_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (fun _ => rfl) PrimeAP.Q43LA.d6_k2_ok PrimeAP.Q43LA.d6_k2_ok
  unfold d6_k4
  rw [d6_k4_val.property]
  exact hraw

private theorem hd_7_k4 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k4_val : {v : List ℕ // v = mulLayerSlice3 43 7 4 0 6 true (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LA.d7_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k4 : List ℕ := d7_k4_val.val
theorem d7_k4_ok : DivOK3 hm hd_7_k4 4 d7_k4 := by
  have hraw : DivOK3 hm hd_7_k4 4 (mulLayerSlice3 43 7 4 0 6 true (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LA.d7_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_7_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (fun _ => rfl) PrimeAP.Q43LA.d7_k2_ok PrimeAP.Q43LA.d7_k2_ok
  unfold d7_k4
  rw [d7_k4_val.property]
  exact hraw

private theorem hd_14_k4 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k4_val : {v : List ℕ // v = mulLayerSlice3 43 14 4 0 6 true (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LA.d14_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k4 : List ℕ := d14_k4_val.val
theorem d14_k4_ok : DivOK3 hm hd_14_k4 4 d14_k4 := by
  have hraw : DivOK3 hm hd_14_k4 4 (mulLayerSlice3 43 14 4 0 6 true (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LA.d14_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_14_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (fun _ => rfl) PrimeAP.Q43LA.d14_k2_ok PrimeAP.Q43LA.d14_k2_ok
  unfold d14_k4
  rw [d14_k4_val.property]
  exact hraw

private theorem hd_21_k4 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k4_val : {v : List ℕ // v = mulLayerSlice3 43 21 4 0 12 true (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LA.d21_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k4 : List ℕ := d21_k4_val.val
theorem d21_k4_ok : DivOK3 hm hd_21_k4 4 d21_k4 := by
  have hraw : DivOK3 hm hd_21_k4 4 (mulLayerSlice3 43 21 4 0 12 true (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LA.d21_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_21_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (fun _ => rfl) PrimeAP.Q43LA.d21_k2_ok PrimeAP.Q43LA.d21_k2_ok
  unfold d21_k4
  rw [d21_k4_val.property]
  exact hraw

private theorem hd_42_k4 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k4_val : {v : List ℕ // v = mulLayerSlice3 43 42 4 0 12 true (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LA.d42_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k4 : List ℕ := d42_k4_val.val
theorem d42_k4_ok : DivOK3 hm hd_42_k4 4 d42_k4 := by
  have hraw : DivOK3 hm hd_42_k4 4 (mulLayerSlice3 43 42 4 0 12 true (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LA.d42_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_42_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (fun _ => rfl) PrimeAP.Q43LA.d42_k2_ok PrimeAP.Q43LA.d42_k2_ok
  unfold d42_k4
  rw [d42_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (3, d3_k4), (6, d6_k4), (7, d7_k4), (14, d14_k4), (21, d21_k4), (42, d42_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d3_k4_ok
  · exact d6_k4_ok
  · exact d7_k4_ok
  · exact d14_k4_ok
  · exact d21_k4_ok
  · exact d42_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 43 1 6 0 1 true (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 43 1 6 0 1 true (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (fun _ => rfl) PrimeAP.Q43LB.d1_k3_ok PrimeAP.Q43LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 43 2 6 0 1 true (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 43 2 6 0 1 true (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (fun _ => rfl) PrimeAP.Q43LB.d2_k3_ok PrimeAP.Q43LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_3_k6 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k6_val : {v : List ℕ // v = mulLayerSlice3 43 3 6 0 2 true (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k6 : List ℕ := d3_k6_val.val
theorem d3_k6_ok : DivOK3 hm hd_3_k6 6 d3_k6 := by
  have hraw : DivOK3 hm hd_3_k6 6 (mulLayerSlice3 43 3 6 0 2 true (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LB.d3_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_3_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (fun _ => rfl) PrimeAP.Q43LB.d3_k3_ok PrimeAP.Q43LB.d3_k3_ok
  unfold d3_k6
  rw [d3_k6_val.property]
  exact hraw

private theorem hd_6_k6 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k6_val : {v : List ℕ // v = mulLayerSlice3 43 6 6 0 2 true (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k6 : List ℕ := d6_k6_val.val
theorem d6_k6_ok : DivOK3 hm hd_6_k6 6 d6_k6 := by
  have hraw : DivOK3 hm hd_6_k6 6 (mulLayerSlice3 43 6 6 0 2 true (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LB.d6_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_6_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (fun _ => rfl) PrimeAP.Q43LB.d6_k3_ok PrimeAP.Q43LB.d6_k3_ok
  unfold d6_k6
  rw [d6_k6_val.property]
  exact hraw

private theorem hd_7_k6 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k6_val : {v : List ℕ // v = mulLayerSlice3 43 7 6 0 6 true (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LB.d7_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k6 : List ℕ := d7_k6_val.val
theorem d7_k6_ok : DivOK3 hm hd_7_k6 6 d7_k6 := by
  have hraw : DivOK3 hm hd_7_k6 6 (mulLayerSlice3 43 7 6 0 6 true (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LB.d7_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_7_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (fun _ => rfl) PrimeAP.Q43LB.d7_k3_ok PrimeAP.Q43LB.d7_k3_ok
  unfold d7_k6
  rw [d7_k6_val.property]
  exact hraw

private theorem hd_14_k6 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k6_val : {v : List ℕ // v = mulLayerSlice3 43 14 6 0 6 true (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LB.d14_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k6 : List ℕ := d14_k6_val.val
theorem d14_k6_ok : DivOK3 hm hd_14_k6 6 d14_k6 := by
  have hraw : DivOK3 hm hd_14_k6 6 (mulLayerSlice3 43 14 6 0 6 true (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LB.d14_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_14_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (fun _ => rfl) PrimeAP.Q43LB.d14_k3_ok PrimeAP.Q43LB.d14_k3_ok
  unfold d14_k6
  rw [d14_k6_val.property]
  exact hraw

private theorem hd_21_k6 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k6_val : {v : List ℕ // v = mulLayerSlice3 43 21 6 0 12 true (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LB.d21_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k6 : List ℕ := d21_k6_val.val
theorem d21_k6_ok : DivOK3 hm hd_21_k6 6 d21_k6 := by
  have hraw : DivOK3 hm hd_21_k6 6 (mulLayerSlice3 43 21 6 0 12 true (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LB.d21_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_21_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (fun _ => rfl) PrimeAP.Q43LB.d21_k3_ok PrimeAP.Q43LB.d21_k3_ok
  unfold d21_k6
  rw [d21_k6_val.property]
  exact hraw

private theorem hd_42_k6 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k6_val : {v : List ℕ // v = mulLayerSlice3 43 42 6 0 12 true (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LB.d42_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k6 : List ℕ := d42_k6_val.val
theorem d42_k6_ok : DivOK3 hm hd_42_k6 6 d42_k6 := by
  have hraw : DivOK3 hm hd_42_k6 6 (mulLayerSlice3 43 42 6 0 12 true (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LB.d42_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_42_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (fun _ => rfl) PrimeAP.Q43LB.d42_k3_ok PrimeAP.Q43LB.d42_k3_ok
  unfold d42_k6
  rw [d42_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (3, d3_k6), (6, d6_k6), (7, d7_k6), (14, d14_k6), (21, d21_k6), (42, d42_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d3_k6_ok
  · exact d6_k6_ok
  · exact d7_k6_ok
  · exact d14_k6_ok
  · exact d21_k6_ok
  · exact d42_k6_ok

end PrimeAP.Q43LC
