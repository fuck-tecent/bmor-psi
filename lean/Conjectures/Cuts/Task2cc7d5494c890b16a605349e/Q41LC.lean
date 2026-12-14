import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LB

namespace PrimeAP.Q41LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 41 := by decide

private theorem divs_cases : ∀ d : Fin 41, d.val ∣ size 41 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 ∨ d.val = 5 ∨ d.val = 8 ∨ d.val = 10 ∨ d.val = 20 ∨ d.val = 40 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 41 1 4 0 1 true (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 41 1 4 0 1 true (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (fun _ => rfl) PrimeAP.Q41LA.d1_k2_ok PrimeAP.Q41LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 41 2 4 0 1 true (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 41 2 4 0 1 true (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (fun _ => rfl) PrimeAP.Q41LA.d2_k2_ok PrimeAP.Q41LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_4_k4 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k4_val : {v : List ℕ // v = mulLayerSlice3 41 4 4 0 2 true (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LA.d4_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k4 : List ℕ := d4_k4_val.val
theorem d4_k4_ok : DivOK3 hm hd_4_k4 4 d4_k4 := by
  have hraw : DivOK3 hm hd_4_k4 4 (mulLayerSlice3 41 4 4 0 2 true (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LA.d4_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_4_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (fun _ => rfl) PrimeAP.Q41LA.d4_k2_ok PrimeAP.Q41LA.d4_k2_ok
  unfold d4_k4
  rw [d4_k4_val.property]
  exact hraw

private theorem hd_5_k4 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k4_val : {v : List ℕ // v = mulLayerSlice3 41 5 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LA.d5_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k4 : List ℕ := d5_k4_val.val
theorem d5_k4_ok : DivOK3 hm hd_5_k4 4 d5_k4 := by
  have hraw : DivOK3 hm hd_5_k4 4 (mulLayerSlice3 41 5 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LA.d5_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_5_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (fun _ => rfl) PrimeAP.Q41LA.d5_k2_ok PrimeAP.Q41LA.d5_k2_ok
  unfold d5_k4
  rw [d5_k4_val.property]
  exact hraw

private theorem hd_8_k4 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k4_val : {v : List ℕ // v = mulLayerSlice3 41 8 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LA.d8_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k4 : List ℕ := d8_k4_val.val
theorem d8_k4_ok : DivOK3 hm hd_8_k4 4 d8_k4 := by
  have hraw : DivOK3 hm hd_8_k4 4 (mulLayerSlice3 41 8 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LA.d8_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_8_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (fun _ => rfl) PrimeAP.Q41LA.d8_k2_ok PrimeAP.Q41LA.d8_k2_ok
  unfold d8_k4
  rw [d8_k4_val.property]
  exact hraw

private theorem hd_10_k4 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k4_val : {v : List ℕ // v = mulLayerSlice3 41 10 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LA.d10_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k4 : List ℕ := d10_k4_val.val
theorem d10_k4_ok : DivOK3 hm hd_10_k4 4 d10_k4 := by
  have hraw : DivOK3 hm hd_10_k4 4 (mulLayerSlice3 41 10 4 0 4 true (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LA.d10_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_10_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (fun _ => rfl) PrimeAP.Q41LA.d10_k2_ok PrimeAP.Q41LA.d10_k2_ok
  unfold d10_k4
  rw [d10_k4_val.property]
  exact hraw

private theorem hd_20_k4 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k4_val : {v : List ℕ // v = mulLayerSlice3 41 20 4 0 8 true (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LA.d20_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k4 : List ℕ := d20_k4_val.val
theorem d20_k4_ok : DivOK3 hm hd_20_k4 4 d20_k4 := by
  have hraw : DivOK3 hm hd_20_k4 4 (mulLayerSlice3 41 20 4 0 8 true (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LA.d20_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_20_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (fun _ => rfl) PrimeAP.Q41LA.d20_k2_ok PrimeAP.Q41LA.d20_k2_ok
  unfold d20_k4
  rw [d20_k4_val.property]
  exact hraw

private theorem hd_40_k4 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k4_val : {v : List ℕ // v = mulLayerKarat40 41 4 true (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LA.d40_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k4 : List ℕ := d40_k4_val.val
theorem d40_k4_ok : DivOK3 hm hd_40_k4 4 d40_k4 := by
  have hraw : DivOK3 hm hd_40_k4 4 (mulLayerKarat40 41 4 true (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LA.d40_k2)) :=
    mulLayerKarat40_divOK (a := 2) (b := 2) hm hd_40_k4 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (fun _ => rfl) PrimeAP.Q41LA.d40_k2_ok PrimeAP.Q41LA.d40_k2_ok
  unfold d40_k4
  rw [d40_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (4, d4_k4), (5, d5_k4), (8, d8_k4), (10, d10_k4), (20, d20_k4), (40, d40_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 41 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d4_k4_ok
  · exact d5_k4_ok
  · exact d8_k4_ok
  · exact d10_k4_ok
  · exact d20_k4_ok
  · exact d40_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 41 1 6 0 1 true (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 41 1 6 0 1 true (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (fun _ => rfl) PrimeAP.Q41LB.d1_k3_ok PrimeAP.Q41LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 41 2 6 0 1 true (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 41 2 6 0 1 true (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (fun _ => rfl) PrimeAP.Q41LB.d2_k3_ok PrimeAP.Q41LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_4_k6 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k6_val : {v : List ℕ // v = mulLayerSlice3 41 4 6 0 2 true (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k6 : List ℕ := d4_k6_val.val
theorem d4_k6_ok : DivOK3 hm hd_4_k6 6 d4_k6 := by
  have hraw : DivOK3 hm hd_4_k6 6 (mulLayerSlice3 41 4 6 0 2 true (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LB.d4_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_4_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (fun _ => rfl) PrimeAP.Q41LB.d4_k3_ok PrimeAP.Q41LB.d4_k3_ok
  unfold d4_k6
  rw [d4_k6_val.property]
  exact hraw

private theorem hd_5_k6 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k6_val : {v : List ℕ // v = mulLayerSlice3 41 5 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k6 : List ℕ := d5_k6_val.val
theorem d5_k6_ok : DivOK3 hm hd_5_k6 6 d5_k6 := by
  have hraw : DivOK3 hm hd_5_k6 6 (mulLayerSlice3 41 5 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LB.d5_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_5_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (fun _ => rfl) PrimeAP.Q41LB.d5_k3_ok PrimeAP.Q41LB.d5_k3_ok
  unfold d5_k6
  rw [d5_k6_val.property]
  exact hraw

private theorem hd_8_k6 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k6_val : {v : List ℕ // v = mulLayerSlice3 41 8 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LB.d8_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k6 : List ℕ := d8_k6_val.val
theorem d8_k6_ok : DivOK3 hm hd_8_k6 6 d8_k6 := by
  have hraw : DivOK3 hm hd_8_k6 6 (mulLayerSlice3 41 8 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LB.d8_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_8_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (fun _ => rfl) PrimeAP.Q41LB.d8_k3_ok PrimeAP.Q41LB.d8_k3_ok
  unfold d8_k6
  rw [d8_k6_val.property]
  exact hraw

private theorem hd_10_k6 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k6_val : {v : List ℕ // v = mulLayerSlice3 41 10 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k6 : List ℕ := d10_k6_val.val
theorem d10_k6_ok : DivOK3 hm hd_10_k6 6 d10_k6 := by
  have hraw : DivOK3 hm hd_10_k6 6 (mulLayerSlice3 41 10 6 0 4 true (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LB.d10_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_10_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (fun _ => rfl) PrimeAP.Q41LB.d10_k3_ok PrimeAP.Q41LB.d10_k3_ok
  unfold d10_k6
  rw [d10_k6_val.property]
  exact hraw

private theorem hd_20_k6 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k6_val : {v : List ℕ // v = mulLayerSlice3 41 20 6 0 8 true (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LB.d20_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k6 : List ℕ := d20_k6_val.val
theorem d20_k6_ok : DivOK3 hm hd_20_k6 6 d20_k6 := by
  have hraw : DivOK3 hm hd_20_k6 6 (mulLayerSlice3 41 20 6 0 8 true (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LB.d20_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_20_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (fun _ => rfl) PrimeAP.Q41LB.d20_k3_ok PrimeAP.Q41LB.d20_k3_ok
  unfold d20_k6
  rw [d20_k6_val.property]
  exact hraw

private theorem hd_40_k6 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k6_val : {v : List ℕ // v = mulLayerKarat40 41 6 true (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LB.d40_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k6 : List ℕ := d40_k6_val.val
theorem d40_k6_ok : DivOK3 hm hd_40_k6 6 d40_k6 := by
  have hraw : DivOK3 hm hd_40_k6 6 (mulLayerKarat40 41 6 true (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LB.d40_k3)) :=
    mulLayerKarat40_divOK (a := 3) (b := 3) hm hd_40_k6 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (fun _ => rfl) PrimeAP.Q41LB.d40_k3_ok PrimeAP.Q41LB.d40_k3_ok
  unfold d40_k6
  rw [d40_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (4, d4_k6), (5, d5_k6), (8, d8_k6), (10, d10_k6), (20, d20_k6), (40, d40_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 41 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d4_k6_ok
  · exact d5_k6_ok
  · exact d8_k6_ok
  · exact d10_k6_ok
  · exact d20_k6_ok
  · exact d40_k6_ok

end PrimeAP.Q41LC
