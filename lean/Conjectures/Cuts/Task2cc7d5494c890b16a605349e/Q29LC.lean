import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29LB

namespace PrimeAP.Q29LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 29 := by decide

private theorem divs_cases : ∀ d : Fin 29, d.val ∣ size 29 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 28 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 29 1 5 0 1 false (IntegerMachine.read PrimeAP.Q29LA.d1_k2) (IntegerMachine.read PrimeAP.Q29LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 29 1 5 0 1 false (IntegerMachine.read PrimeAP.Q29LA.d1_k2) (IntegerMachine.read PrimeAP.Q29LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d1_k2) (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (by simp) PrimeAP.Q29LA.d1_k2_ok PrimeAP.Q29LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 29 2 5 0 1 false (IntegerMachine.read PrimeAP.Q29LA.d2_k2) (IntegerMachine.read PrimeAP.Q29LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 29 2 5 0 1 false (IntegerMachine.read PrimeAP.Q29LA.d2_k2) (IntegerMachine.read PrimeAP.Q29LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d2_k2) (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (by simp) PrimeAP.Q29LA.d2_k2_ok PrimeAP.Q29LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_4_k5 : (4 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k5_val : {v : List ℕ // v = mulLayerSlice3 29 4 5 0 2 false (IntegerMachine.read PrimeAP.Q29LA.d4_k2) (IntegerMachine.read PrimeAP.Q29LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k5 : List ℕ := d4_k5_val.val
theorem d4_k5_ok : DivOK3 hm hd_4_k5 5 d4_k5 := by
  have hraw : DivOK3 hm hd_4_k5 5 (mulLayerSlice3 29 4 5 0 2 false (IntegerMachine.read PrimeAP.Q29LA.d4_k2) (IntegerMachine.read PrimeAP.Q29LB.d4_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_4_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d4_k2) (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (by simp) PrimeAP.Q29LA.d4_k2_ok PrimeAP.Q29LB.d4_k3_ok
  unfold d4_k5
  rw [d4_k5_val.property]
  exact hraw

private theorem hd_7_k5 : (7 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k5_val : {v : List ℕ // v = mulLayerSlice3 29 7 5 0 6 false (IntegerMachine.read PrimeAP.Q29LA.d7_k2) (IntegerMachine.read PrimeAP.Q29LB.d7_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k5 : List ℕ := d7_k5_val.val
theorem d7_k5_ok : DivOK3 hm hd_7_k5 5 d7_k5 := by
  have hraw : DivOK3 hm hd_7_k5 5 (mulLayerSlice3 29 7 5 0 6 false (IntegerMachine.read PrimeAP.Q29LA.d7_k2) (IntegerMachine.read PrimeAP.Q29LB.d7_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_7_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d7_k2) (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (by simp) PrimeAP.Q29LA.d7_k2_ok PrimeAP.Q29LB.d7_k3_ok
  unfold d7_k5
  rw [d7_k5_val.property]
  exact hraw

private theorem hd_14_k5 : (14 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k5_val : {v : List ℕ // v = mulLayerSlice3 29 14 5 0 6 false (IntegerMachine.read PrimeAP.Q29LA.d14_k2) (IntegerMachine.read PrimeAP.Q29LB.d14_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k5 : List ℕ := d14_k5_val.val
theorem d14_k5_ok : DivOK3 hm hd_14_k5 5 d14_k5 := by
  have hraw : DivOK3 hm hd_14_k5 5 (mulLayerSlice3 29 14 5 0 6 false (IntegerMachine.read PrimeAP.Q29LA.d14_k2) (IntegerMachine.read PrimeAP.Q29LB.d14_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_14_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d14_k2) (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (by simp) PrimeAP.Q29LA.d14_k2_ok PrimeAP.Q29LB.d14_k3_ok
  unfold d14_k5
  rw [d14_k5_val.property]
  exact hraw

private theorem hd_28_k5 : (28 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d28_k5_val : {v : List ℕ // v = mulLayerSlice3 29 28 5 0 12 false (IntegerMachine.read PrimeAP.Q29LA.d28_k2) (IntegerMachine.read PrimeAP.Q29LB.d28_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d28_k5 : List ℕ := d28_k5_val.val
theorem d28_k5_ok : DivOK3 hm hd_28_k5 5 d28_k5 := by
  have hraw : DivOK3 hm hd_28_k5 5 (mulLayerSlice3 29 28 5 0 12 false (IntegerMachine.read PrimeAP.Q29LA.d28_k2) (IntegerMachine.read PrimeAP.Q29LB.d28_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_28_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LA.d28_k2) (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (by simp) PrimeAP.Q29LA.d28_k2_ok PrimeAP.Q29LB.d28_k3_ok
  unfold d28_k5
  rw [d28_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (4, d4_k5), (7, d7_k5), (14, d14_k5), (28, d28_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 29 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d4_k5_ok
  · exact d7_k5_ok
  · exact d14_k5_ok
  · exact d28_k5_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 29 1 6 0 1 true (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 29 1 6 0 1 true (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (fun _ => rfl) PrimeAP.Q29LB.d1_k3_ok PrimeAP.Q29LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 29 2 6 0 1 true (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 29 2 6 0 1 true (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (fun _ => rfl) PrimeAP.Q29LB.d2_k3_ok PrimeAP.Q29LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_4_k6 : (4 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k6_val : {v : List ℕ // v = mulLayerSlice3 29 4 6 0 2 true (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k6 : List ℕ := d4_k6_val.val
theorem d4_k6_ok : DivOK3 hm hd_4_k6 6 d4_k6 := by
  have hraw : DivOK3 hm hd_4_k6 6 (mulLayerSlice3 29 4 6 0 2 true (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_4_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (fun _ => rfl) PrimeAP.Q29LB.d4_k3_ok PrimeAP.Q29LB.d4_k3_ok
  unfold d4_k6
  rw [d4_k6_val.property]
  exact hraw

private theorem hd_7_k6 : (7 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k6_val : {v : List ℕ // v = mulLayerSlice3 29 7 6 0 6 true (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k6 : List ℕ := d7_k6_val.val
theorem d7_k6_ok : DivOK3 hm hd_7_k6 6 d7_k6 := by
  have hraw : DivOK3 hm hd_7_k6 6 (mulLayerSlice3 29 7 6 0 6 true (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_7_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (fun _ => rfl) PrimeAP.Q29LB.d7_k3_ok PrimeAP.Q29LB.d7_k3_ok
  unfold d7_k6
  rw [d7_k6_val.property]
  exact hraw

private theorem hd_14_k6 : (14 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k6_val : {v : List ℕ // v = mulLayerSlice3 29 14 6 0 6 true (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k6 : List ℕ := d14_k6_val.val
theorem d14_k6_ok : DivOK3 hm hd_14_k6 6 d14_k6 := by
  have hraw : DivOK3 hm hd_14_k6 6 (mulLayerSlice3 29 14 6 0 6 true (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_14_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (fun _ => rfl) PrimeAP.Q29LB.d14_k3_ok PrimeAP.Q29LB.d14_k3_ok
  unfold d14_k6
  rw [d14_k6_val.property]
  exact hraw

private theorem hd_28_k6 : (28 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d28_k6_val : {v : List ℕ // v = mulLayerSlice3 29 28 6 0 12 true (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d28_k6 : List ℕ := d28_k6_val.val
theorem d28_k6_ok : DivOK3 hm hd_28_k6 6 d28_k6 := by
  have hraw : DivOK3 hm hd_28_k6 6 (mulLayerSlice3 29 28 6 0 12 true (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_28_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (fun _ => rfl) PrimeAP.Q29LB.d28_k3_ok PrimeAP.Q29LB.d28_k3_ok
  unfold d28_k6
  rw [d28_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (4, d4_k6), (7, d7_k6), (14, d14_k6), (28, d28_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 29 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d4_k6_ok
  · exact d7_k6_ok
  · exact d14_k6_ok
  · exact d28_k6_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 29 1 7 0 1 false (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 29 1 7 0 1 false (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d1_k3) (IntegerMachine.read PrimeAP.Q29LB.d1_k4) (by simp) PrimeAP.Q29LB.d1_k3_ok PrimeAP.Q29LB.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 29 2 7 0 1 false (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 29 2 7 0 1 false (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d2_k3) (IntegerMachine.read PrimeAP.Q29LB.d2_k4) (by simp) PrimeAP.Q29LB.d2_k3_ok PrimeAP.Q29LB.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_4_k7 : (4 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k7_val : {v : List ℕ // v = mulLayerSlice3 29 4 7 0 2 false (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k7 : List ℕ := d4_k7_val.val
theorem d4_k7_ok : DivOK3 hm hd_4_k7 7 d4_k7 := by
  have hraw : DivOK3 hm hd_4_k7 7 (mulLayerSlice3 29 4 7 0 2 false (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_4_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d4_k3) (IntegerMachine.read PrimeAP.Q29LB.d4_k4) (by simp) PrimeAP.Q29LB.d4_k3_ok PrimeAP.Q29LB.d4_k4_ok
  unfold d4_k7
  rw [d4_k7_val.property]
  exact hraw

private theorem hd_7_k7 : (7 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k7_val : {v : List ℕ // v = mulLayerSlice3 29 7 7 0 6 false (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k7 : List ℕ := d7_k7_val.val
theorem d7_k7_ok : DivOK3 hm hd_7_k7 7 d7_k7 := by
  have hraw : DivOK3 hm hd_7_k7 7 (mulLayerSlice3 29 7 7 0 6 false (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_7_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d7_k3) (IntegerMachine.read PrimeAP.Q29LB.d7_k4) (by simp) PrimeAP.Q29LB.d7_k3_ok PrimeAP.Q29LB.d7_k4_ok
  unfold d7_k7
  rw [d7_k7_val.property]
  exact hraw

private theorem hd_14_k7 : (14 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k7_val : {v : List ℕ // v = mulLayerSlice3 29 14 7 0 6 false (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k7 : List ℕ := d14_k7_val.val
theorem d14_k7_ok : DivOK3 hm hd_14_k7 7 d14_k7 := by
  have hraw : DivOK3 hm hd_14_k7 7 (mulLayerSlice3 29 14 7 0 6 false (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_14_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d14_k3) (IntegerMachine.read PrimeAP.Q29LB.d14_k4) (by simp) PrimeAP.Q29LB.d14_k3_ok PrimeAP.Q29LB.d14_k4_ok
  unfold d14_k7
  rw [d14_k7_val.property]
  exact hraw

private theorem hd_28_k7 : (28 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d28_k7_val : {v : List ℕ // v = mulLayerSlice3 29 28 7 0 12 false (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d28_k7 : List ℕ := d28_k7_val.val
theorem d28_k7_ok : DivOK3 hm hd_28_k7 7 d28_k7 := by
  have hraw : DivOK3 hm hd_28_k7 7 (mulLayerSlice3 29 28 7 0 12 false (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_28_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q29LB.d28_k3) (IntegerMachine.read PrimeAP.Q29LB.d28_k4) (by simp) PrimeAP.Q29LB.d28_k3_ok PrimeAP.Q29LB.d28_k4_ok
  unfold d28_k7
  rw [d28_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (4, d4_k7), (7, d7_k7), (14, d14_k7), (28, d28_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 29 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d4_k7_ok
  · exact d7_k7_ok
  · exact d14_k7_ok
  · exact d28_k7_ok

end PrimeAP.Q29LC
