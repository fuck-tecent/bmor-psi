import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13LB

namespace PrimeAP.Q13LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 13 := by decide

private theorem divs_cases : ∀ d : Fin 13, d.val ∣ size 13 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 12 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 13 1 4 0 1 true (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 13 1 4 0 1 true (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (fun _ => rfl) PrimeAP.Q13LA.d1_k2_ok PrimeAP.Q13LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 13 2 4 0 1 true (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 13 2 4 0 1 true (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (fun _ => rfl) PrimeAP.Q13LA.d2_k2_ok PrimeAP.Q13LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_3_k4 : (3 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k4_val : {v : List ℕ // v = mulLayerSlice3 13 3 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LA.d3_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k4 : List ℕ := d3_k4_val.val
theorem d3_k4_ok : DivOK3 hm hd_3_k4 4 d3_k4 := by
  have hraw : DivOK3 hm hd_3_k4 4 (mulLayerSlice3 13 3 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LA.d3_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_3_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (fun _ => rfl) PrimeAP.Q13LA.d3_k2_ok PrimeAP.Q13LA.d3_k2_ok
  unfold d3_k4
  rw [d3_k4_val.property]
  exact hraw

private theorem hd_4_k4 : (4 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k4_val : {v : List ℕ // v = mulLayerSlice3 13 4 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LA.d4_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k4 : List ℕ := d4_k4_val.val
theorem d4_k4_ok : DivOK3 hm hd_4_k4 4 d4_k4 := by
  have hraw : DivOK3 hm hd_4_k4 4 (mulLayerSlice3 13 4 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LA.d4_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_4_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (fun _ => rfl) PrimeAP.Q13LA.d4_k2_ok PrimeAP.Q13LA.d4_k2_ok
  unfold d4_k4
  rw [d4_k4_val.property]
  exact hraw

private theorem hd_6_k4 : (6 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k4_val : {v : List ℕ // v = mulLayerSlice3 13 6 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LA.d6_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k4 : List ℕ := d6_k4_val.val
theorem d6_k4_ok : DivOK3 hm hd_6_k4 4 d6_k4 := by
  have hraw : DivOK3 hm hd_6_k4 4 (mulLayerSlice3 13 6 4 0 2 true (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LA.d6_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_6_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (fun _ => rfl) PrimeAP.Q13LA.d6_k2_ok PrimeAP.Q13LA.d6_k2_ok
  unfold d6_k4
  rw [d6_k4_val.property]
  exact hraw

private theorem hd_12_k4 : (12 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k4_val : {v : List ℕ // v = mulLayerSlice3 13 12 4 0 4 true (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LA.d12_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k4 : List ℕ := d12_k4_val.val
theorem d12_k4_ok : DivOK3 hm hd_12_k4 4 d12_k4 := by
  have hraw : DivOK3 hm hd_12_k4 4 (mulLayerSlice3 13 12 4 0 4 true (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LA.d12_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_12_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (fun _ => rfl) PrimeAP.Q13LA.d12_k2_ok PrimeAP.Q13LA.d12_k2_ok
  unfold d12_k4
  rw [d12_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (3, d3_k4), (4, d4_k4), (6, d6_k4), (12, d12_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 13 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d3_k4_ok
  · exact d4_k4_ok
  · exact d6_k4_ok
  · exact d12_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 13 1 6 0 1 true (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 13 1 6 0 1 true (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (fun _ => rfl) PrimeAP.Q13LB.d1_k3_ok PrimeAP.Q13LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 13 2 6 0 1 true (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 13 2 6 0 1 true (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (fun _ => rfl) PrimeAP.Q13LB.d2_k3_ok PrimeAP.Q13LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_3_k6 : (3 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k6_val : {v : List ℕ // v = mulLayerSlice3 13 3 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k6 : List ℕ := d3_k6_val.val
theorem d3_k6_ok : DivOK3 hm hd_3_k6 6 d3_k6 := by
  have hraw : DivOK3 hm hd_3_k6 6 (mulLayerSlice3 13 3 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LB.d3_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_3_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (fun _ => rfl) PrimeAP.Q13LB.d3_k3_ok PrimeAP.Q13LB.d3_k3_ok
  unfold d3_k6
  rw [d3_k6_val.property]
  exact hraw

private theorem hd_4_k6 : (4 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k6_val : {v : List ℕ // v = mulLayerSlice3 13 4 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k6 : List ℕ := d4_k6_val.val
theorem d4_k6_ok : DivOK3 hm hd_4_k6 6 d4_k6 := by
  have hraw : DivOK3 hm hd_4_k6 6 (mulLayerSlice3 13 4 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LB.d4_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_4_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (fun _ => rfl) PrimeAP.Q13LB.d4_k3_ok PrimeAP.Q13LB.d4_k3_ok
  unfold d4_k6
  rw [d4_k6_val.property]
  exact hraw

private theorem hd_6_k6 : (6 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k6_val : {v : List ℕ // v = mulLayerSlice3 13 6 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k6 : List ℕ := d6_k6_val.val
theorem d6_k6_ok : DivOK3 hm hd_6_k6 6 d6_k6 := by
  have hraw : DivOK3 hm hd_6_k6 6 (mulLayerSlice3 13 6 6 0 2 true (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LB.d6_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_6_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (fun _ => rfl) PrimeAP.Q13LB.d6_k3_ok PrimeAP.Q13LB.d6_k3_ok
  unfold d6_k6
  rw [d6_k6_val.property]
  exact hraw

private theorem hd_12_k6 : (12 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k6_val : {v : List ℕ // v = mulLayerSlice3 13 12 6 0 4 true (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LB.d12_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k6 : List ℕ := d12_k6_val.val
theorem d12_k6_ok : DivOK3 hm hd_12_k6 6 d12_k6 := by
  have hraw : DivOK3 hm hd_12_k6 6 (mulLayerSlice3 13 12 6 0 4 true (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LB.d12_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_12_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (fun _ => rfl) PrimeAP.Q13LB.d12_k3_ok PrimeAP.Q13LB.d12_k3_ok
  unfold d12_k6
  rw [d12_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (3, d3_k6), (4, d4_k6), (6, d6_k6), (12, d12_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 13 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d3_k6_ok
  · exact d4_k6_ok
  · exact d6_k6_ok
  · exact d12_k6_ok

end PrimeAP.Q13LC
