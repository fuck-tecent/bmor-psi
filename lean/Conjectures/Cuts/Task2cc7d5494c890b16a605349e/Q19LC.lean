import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LB

namespace PrimeAP.Q19LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 19 := by decide

private theorem divs_cases : ∀ d : Fin 19, d.val ∣ size 19 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 9 ∨ d.val = 18 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 19 1 4 0 1 true (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 19 1 4 0 1 true (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (fun _ => rfl) PrimeAP.Q19LA.d1_k2_ok PrimeAP.Q19LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 19 2 4 0 1 true (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 19 2 4 0 1 true (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (fun _ => rfl) PrimeAP.Q19LA.d2_k2_ok PrimeAP.Q19LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_3_k4 : (3 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k4_val : {v : List ℕ // v = mulLayerSlice3 19 3 4 0 2 true (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LA.d3_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k4 : List ℕ := d3_k4_val.val
theorem d3_k4_ok : DivOK3 hm hd_3_k4 4 d3_k4 := by
  have hraw : DivOK3 hm hd_3_k4 4 (mulLayerSlice3 19 3 4 0 2 true (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LA.d3_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_3_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (fun _ => rfl) PrimeAP.Q19LA.d3_k2_ok PrimeAP.Q19LA.d3_k2_ok
  unfold d3_k4
  rw [d3_k4_val.property]
  exact hraw

private theorem hd_6_k4 : (6 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k4_val : {v : List ℕ // v = mulLayerSlice3 19 6 4 0 2 true (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LA.d6_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k4 : List ℕ := d6_k4_val.val
theorem d6_k4_ok : DivOK3 hm hd_6_k4 4 d6_k4 := by
  have hraw : DivOK3 hm hd_6_k4 4 (mulLayerSlice3 19 6 4 0 2 true (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LA.d6_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_6_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (fun _ => rfl) PrimeAP.Q19LA.d6_k2_ok PrimeAP.Q19LA.d6_k2_ok
  unfold d6_k4
  rw [d6_k4_val.property]
  exact hraw

private theorem hd_9_k4 : (9 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k4_val : {v : List ℕ // v = mulLayerSlice3 19 9 4 0 6 true (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LA.d9_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k4 : List ℕ := d9_k4_val.val
theorem d9_k4_ok : DivOK3 hm hd_9_k4 4 d9_k4 := by
  have hraw : DivOK3 hm hd_9_k4 4 (mulLayerSlice3 19 9 4 0 6 true (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LA.d9_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_9_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (fun _ => rfl) PrimeAP.Q19LA.d9_k2_ok PrimeAP.Q19LA.d9_k2_ok
  unfold d9_k4
  rw [d9_k4_val.property]
  exact hraw

private theorem hd_18_k4 : (18 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k4_val : {v : List ℕ // v = mulLayerSlice3 19 18 4 0 6 true (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LA.d18_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k4 : List ℕ := d18_k4_val.val
theorem d18_k4_ok : DivOK3 hm hd_18_k4 4 d18_k4 := by
  have hraw : DivOK3 hm hd_18_k4 4 (mulLayerSlice3 19 18 4 0 6 true (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LA.d18_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_18_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (fun _ => rfl) PrimeAP.Q19LA.d18_k2_ok PrimeAP.Q19LA.d18_k2_ok
  unfold d18_k4
  rw [d18_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (3, d3_k4), (6, d6_k4), (9, d9_k4), (18, d18_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 19 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d3_k4_ok
  · exact d6_k4_ok
  · exact d9_k4_ok
  · exact d18_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 19 1 6 0 1 true (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 19 1 6 0 1 true (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (fun _ => rfl) PrimeAP.Q19LB.d1_k3_ok PrimeAP.Q19LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 19 2 6 0 1 true (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 19 2 6 0 1 true (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (fun _ => rfl) PrimeAP.Q19LB.d2_k3_ok PrimeAP.Q19LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_3_k6 : (3 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k6_val : {v : List ℕ // v = mulLayerSlice3 19 3 6 0 2 true (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k6 : List ℕ := d3_k6_val.val
theorem d3_k6_ok : DivOK3 hm hd_3_k6 6 d3_k6 := by
  have hraw : DivOK3 hm hd_3_k6 6 (mulLayerSlice3 19 3 6 0 2 true (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LB.d3_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_3_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (fun _ => rfl) PrimeAP.Q19LB.d3_k3_ok PrimeAP.Q19LB.d3_k3_ok
  unfold d3_k6
  rw [d3_k6_val.property]
  exact hraw

private theorem hd_6_k6 : (6 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k6_val : {v : List ℕ // v = mulLayerSlice3 19 6 6 0 2 true (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k6 : List ℕ := d6_k6_val.val
theorem d6_k6_ok : DivOK3 hm hd_6_k6 6 d6_k6 := by
  have hraw : DivOK3 hm hd_6_k6 6 (mulLayerSlice3 19 6 6 0 2 true (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LB.d6_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_6_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (fun _ => rfl) PrimeAP.Q19LB.d6_k3_ok PrimeAP.Q19LB.d6_k3_ok
  unfold d6_k6
  rw [d6_k6_val.property]
  exact hraw

private theorem hd_9_k6 : (9 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k6_val : {v : List ℕ // v = mulLayerSlice3 19 9 6 0 6 true (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LB.d9_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k6 : List ℕ := d9_k6_val.val
theorem d9_k6_ok : DivOK3 hm hd_9_k6 6 d9_k6 := by
  have hraw : DivOK3 hm hd_9_k6 6 (mulLayerSlice3 19 9 6 0 6 true (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LB.d9_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_9_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (fun _ => rfl) PrimeAP.Q19LB.d9_k3_ok PrimeAP.Q19LB.d9_k3_ok
  unfold d9_k6
  rw [d9_k6_val.property]
  exact hraw

private theorem hd_18_k6 : (18 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k6_val : {v : List ℕ // v = mulLayerSlice3 19 18 6 0 6 true (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LB.d18_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k6 : List ℕ := d18_k6_val.val
theorem d18_k6_ok : DivOK3 hm hd_18_k6 6 d18_k6 := by
  have hraw : DivOK3 hm hd_18_k6 6 (mulLayerSlice3 19 18 6 0 6 true (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LB.d18_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_18_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (fun _ => rfl) PrimeAP.Q19LB.d18_k3_ok PrimeAP.Q19LB.d18_k3_ok
  unfold d18_k6
  rw [d18_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (3, d3_k6), (6, d6_k6), (9, d9_k6), (18, d18_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 19 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d3_k6_ok
  · exact d6_k6_ok
  · exact d9_k6_ok
  · exact d18_k6_ok

end PrimeAP.Q19LC
