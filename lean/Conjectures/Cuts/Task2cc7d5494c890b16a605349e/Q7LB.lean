import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q7LA

namespace PrimeAP.Q7LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 7 := by decide

private theorem divs_cases : ∀ d : Fin 7, d.val ∣ size 7 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 7 1 4 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 7 1 4 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (fun _ => rfl) PrimeAP.Q7LA.d1_k2_ok PrimeAP.Q7LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 7 2 4 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 7 2 4 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (fun _ => rfl) PrimeAP.Q7LA.d2_k2_ok PrimeAP.Q7LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_3_k4 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k4_val : {v : List ℕ // v = mulLayerSlice3 7 3 4 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k4 : List ℕ := d3_k4_val.val
theorem d3_k4_ok : DivOK3 hm hd_3_k4 4 d3_k4 := by
  have hraw : DivOK3 hm hd_3_k4 4 (mulLayerSlice3 7 3 4 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_3_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (fun _ => rfl) PrimeAP.Q7LA.d3_k2_ok PrimeAP.Q7LA.d3_k2_ok
  unfold d3_k4
  rw [d3_k4_val.property]
  exact hraw

private theorem hd_6_k4 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k4_val : {v : List ℕ // v = mulLayerSlice3 7 6 4 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k4 : List ℕ := d6_k4_val.val
theorem d6_k4_ok : DivOK3 hm hd_6_k4 4 d6_k4 := by
  have hraw : DivOK3 hm hd_6_k4 4 (mulLayerSlice3 7 6 4 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_6_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (fun _ => rfl) PrimeAP.Q7LA.d6_k2_ok PrimeAP.Q7LA.d6_k2_ok
  unfold d6_k4
  rw [d6_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (3, d3_k4), (6, d6_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d3_k4_ok
  · exact d6_k4_ok

private theorem hd_1_k5 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 7 1 5 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 7 1 5 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d1_k2) (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (by simp) PrimeAP.Q7LA.d1_k2_ok PrimeAP.Q7LA.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 7 2 5 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 7 2 5 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d2_k2) (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (by simp) PrimeAP.Q7LA.d2_k2_ok PrimeAP.Q7LA.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 7 3 5 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 7 3 5 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d3_k2) (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (by simp) PrimeAP.Q7LA.d3_k2_ok PrimeAP.Q7LA.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 7 6 5 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 7 6 5 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d6_k2) (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (by simp) PrimeAP.Q7LA.d6_k2_ok PrimeAP.Q7LA.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (6, d6_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d6_k5_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 7 1 6 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read PrimeAP.Q7LA.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 7 1 6 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read PrimeAP.Q7LA.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (fun _ => rfl) PrimeAP.Q7LA.d1_k3_ok PrimeAP.Q7LA.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 7 2 6 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read PrimeAP.Q7LA.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 7 2 6 0 1 true (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read PrimeAP.Q7LA.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (fun _ => rfl) PrimeAP.Q7LA.d2_k3_ok PrimeAP.Q7LA.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_3_k6 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k6_val : {v : List ℕ // v = mulLayerSlice3 7 3 6 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read PrimeAP.Q7LA.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k6 : List ℕ := d3_k6_val.val
theorem d3_k6_ok : DivOK3 hm hd_3_k6 6 d3_k6 := by
  have hraw : DivOK3 hm hd_3_k6 6 (mulLayerSlice3 7 3 6 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read PrimeAP.Q7LA.d3_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_3_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (fun _ => rfl) PrimeAP.Q7LA.d3_k3_ok PrimeAP.Q7LA.d3_k3_ok
  unfold d3_k6
  rw [d3_k6_val.property]
  exact hraw

private theorem hd_6_k6 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k6_val : {v : List ℕ // v = mulLayerSlice3 7 6 6 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read PrimeAP.Q7LA.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k6 : List ℕ := d6_k6_val.val
theorem d6_k6_ok : DivOK3 hm hd_6_k6 6 d6_k6 := by
  have hraw : DivOK3 hm hd_6_k6 6 (mulLayerSlice3 7 6 6 0 2 true (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read PrimeAP.Q7LA.d6_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_6_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (fun _ => rfl) PrimeAP.Q7LA.d6_k3_ok PrimeAP.Q7LA.d6_k3_ok
  unfold d6_k6
  rw [d6_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (3, d3_k6), (6, d6_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d3_k6_ok
  · exact d6_k6_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 7 1 7 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 7 1 7 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d1_k3) (IntegerMachine.read d1_k4) (by simp) PrimeAP.Q7LA.d1_k3_ok d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 7 2 7 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 7 2 7 0 1 false (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d2_k3) (IntegerMachine.read d2_k4) (by simp) PrimeAP.Q7LA.d2_k3_ok d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 7 3 7 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 7 3 7 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d3_k3) (IntegerMachine.read d3_k4) (by simp) PrimeAP.Q7LA.d3_k3_ok d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 7 6 7 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 7 6 7 0 2 false (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q7LA.d6_k3) (IntegerMachine.read d6_k4) (by simp) PrimeAP.Q7LA.d6_k3_ok d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (6, d6_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d6_k7_ok

end PrimeAP.Q7LB
