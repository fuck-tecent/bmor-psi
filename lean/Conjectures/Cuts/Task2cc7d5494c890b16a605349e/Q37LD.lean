import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37LC

namespace PrimeAP.Q37LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 37 := by decide

private theorem divs_cases : ∀ d : Fin 37, d.val ∣ size 37 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 9 ∨ d.val = 12 ∨ d.val = 18 ∨ d.val = 36 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 37 1 5 0 1 false (IntegerMachine.read PrimeAP.Q37LA.d1_k2) (IntegerMachine.read PrimeAP.Q37LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 37 1 5 0 1 false (IntegerMachine.read PrimeAP.Q37LA.d1_k2) (IntegerMachine.read PrimeAP.Q37LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d1_k2) (IntegerMachine.read PrimeAP.Q37LB.d1_k3) (by simp) PrimeAP.Q37LA.d1_k2_ok PrimeAP.Q37LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 37 2 5 0 1 false (IntegerMachine.read PrimeAP.Q37LA.d2_k2) (IntegerMachine.read PrimeAP.Q37LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 37 2 5 0 1 false (IntegerMachine.read PrimeAP.Q37LA.d2_k2) (IntegerMachine.read PrimeAP.Q37LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d2_k2) (IntegerMachine.read PrimeAP.Q37LB.d2_k3) (by simp) PrimeAP.Q37LA.d2_k2_ok PrimeAP.Q37LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 37 3 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d3_k2) (IntegerMachine.read PrimeAP.Q37LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 37 3 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d3_k2) (IntegerMachine.read PrimeAP.Q37LB.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d3_k2) (IntegerMachine.read PrimeAP.Q37LB.d3_k3) (by simp) PrimeAP.Q37LA.d3_k2_ok PrimeAP.Q37LB.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_4_k5 : (4 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k5_val : {v : List ℕ // v = mulLayerSlice3 37 4 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d4_k2) (IntegerMachine.read PrimeAP.Q37LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k5 : List ℕ := d4_k5_val.val
theorem d4_k5_ok : DivOK3 hm hd_4_k5 5 d4_k5 := by
  have hraw : DivOK3 hm hd_4_k5 5 (mulLayerSlice3 37 4 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d4_k2) (IntegerMachine.read PrimeAP.Q37LB.d4_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_4_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d4_k2) (IntegerMachine.read PrimeAP.Q37LB.d4_k3) (by simp) PrimeAP.Q37LA.d4_k2_ok PrimeAP.Q37LB.d4_k3_ok
  unfold d4_k5
  rw [d4_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 37 6 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d6_k2) (IntegerMachine.read PrimeAP.Q37LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 37 6 5 0 2 false (IntegerMachine.read PrimeAP.Q37LA.d6_k2) (IntegerMachine.read PrimeAP.Q37LB.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d6_k2) (IntegerMachine.read PrimeAP.Q37LB.d6_k3) (by simp) PrimeAP.Q37LA.d6_k2_ok PrimeAP.Q37LB.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

private theorem hd_9_k5 : (9 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k5_val : {v : List ℕ // v = mulLayerSlice3 37 9 5 0 6 false (IntegerMachine.read PrimeAP.Q37LA.d9_k2) (IntegerMachine.read PrimeAP.Q37LB.d9_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k5 : List ℕ := d9_k5_val.val
theorem d9_k5_ok : DivOK3 hm hd_9_k5 5 d9_k5 := by
  have hraw : DivOK3 hm hd_9_k5 5 (mulLayerSlice3 37 9 5 0 6 false (IntegerMachine.read PrimeAP.Q37LA.d9_k2) (IntegerMachine.read PrimeAP.Q37LB.d9_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_9_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d9_k2) (IntegerMachine.read PrimeAP.Q37LB.d9_k3) (by simp) PrimeAP.Q37LA.d9_k2_ok PrimeAP.Q37LB.d9_k3_ok
  unfold d9_k5
  rw [d9_k5_val.property]
  exact hraw

private theorem hd_12_k5 : (12 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k5_val : {v : List ℕ // v = mulLayerSlice3 37 12 5 0 4 false (IntegerMachine.read PrimeAP.Q37LA.d12_k2) (IntegerMachine.read PrimeAP.Q37LB.d12_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k5 : List ℕ := d12_k5_val.val
theorem d12_k5_ok : DivOK3 hm hd_12_k5 5 d12_k5 := by
  have hraw : DivOK3 hm hd_12_k5 5 (mulLayerSlice3 37 12 5 0 4 false (IntegerMachine.read PrimeAP.Q37LA.d12_k2) (IntegerMachine.read PrimeAP.Q37LB.d12_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_12_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d12_k2) (IntegerMachine.read PrimeAP.Q37LB.d12_k3) (by simp) PrimeAP.Q37LA.d12_k2_ok PrimeAP.Q37LB.d12_k3_ok
  unfold d12_k5
  rw [d12_k5_val.property]
  exact hraw

private theorem hd_18_k5 : (18 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k5_val : {v : List ℕ // v = mulLayerSlice3 37 18 5 0 6 false (IntegerMachine.read PrimeAP.Q37LA.d18_k2) (IntegerMachine.read PrimeAP.Q37LB.d18_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k5 : List ℕ := d18_k5_val.val
theorem d18_k5_ok : DivOK3 hm hd_18_k5 5 d18_k5 := by
  have hraw : DivOK3 hm hd_18_k5 5 (mulLayerSlice3 37 18 5 0 6 false (IntegerMachine.read PrimeAP.Q37LA.d18_k2) (IntegerMachine.read PrimeAP.Q37LB.d18_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_18_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d18_k2) (IntegerMachine.read PrimeAP.Q37LB.d18_k3) (by simp) PrimeAP.Q37LA.d18_k2_ok PrimeAP.Q37LB.d18_k3_ok
  unfold d18_k5
  rw [d18_k5_val.property]
  exact hraw

private theorem hd_36_k5 : (36 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d36_k5_val : {v : List ℕ // v = mulLayerSlice3 37 36 5 0 12 false (IntegerMachine.read PrimeAP.Q37LA.d36_k2) (IntegerMachine.read PrimeAP.Q37LB.d36_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d36_k5 : List ℕ := d36_k5_val.val
theorem d36_k5_ok : DivOK3 hm hd_36_k5 5 d36_k5 := by
  have hraw : DivOK3 hm hd_36_k5 5 (mulLayerSlice3 37 36 5 0 12 false (IntegerMachine.read PrimeAP.Q37LA.d36_k2) (IntegerMachine.read PrimeAP.Q37LB.d36_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_36_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LA.d36_k2) (IntegerMachine.read PrimeAP.Q37LB.d36_k3) (by simp) PrimeAP.Q37LA.d36_k2_ok PrimeAP.Q37LB.d36_k3_ok
  unfold d36_k5
  rw [d36_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (4, d4_k5), (6, d6_k5), (9, d9_k5), (12, d12_k5), (18, d18_k5), (36, d36_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 37 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d4_k5_ok
  · exact d6_k5_ok
  · exact d9_k5_ok
  · exact d12_k5_ok
  · exact d18_k5_ok
  · exact d36_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 37 1 7 0 1 false (IntegerMachine.read PrimeAP.Q37LB.d1_k3) (IntegerMachine.read PrimeAP.Q37LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 37 1 7 0 1 false (IntegerMachine.read PrimeAP.Q37LB.d1_k3) (IntegerMachine.read PrimeAP.Q37LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d1_k3) (IntegerMachine.read PrimeAP.Q37LC.d1_k4) (by simp) PrimeAP.Q37LB.d1_k3_ok PrimeAP.Q37LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 37 2 7 0 1 false (IntegerMachine.read PrimeAP.Q37LB.d2_k3) (IntegerMachine.read PrimeAP.Q37LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 37 2 7 0 1 false (IntegerMachine.read PrimeAP.Q37LB.d2_k3) (IntegerMachine.read PrimeAP.Q37LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d2_k3) (IntegerMachine.read PrimeAP.Q37LC.d2_k4) (by simp) PrimeAP.Q37LB.d2_k3_ok PrimeAP.Q37LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 37 3 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d3_k3) (IntegerMachine.read PrimeAP.Q37LC.d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 37 3 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d3_k3) (IntegerMachine.read PrimeAP.Q37LC.d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d3_k3) (IntegerMachine.read PrimeAP.Q37LC.d3_k4) (by simp) PrimeAP.Q37LB.d3_k3_ok PrimeAP.Q37LC.d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_4_k7 : (4 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k7_val : {v : List ℕ // v = mulLayerSlice3 37 4 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d4_k3) (IntegerMachine.read PrimeAP.Q37LC.d4_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k7 : List ℕ := d4_k7_val.val
theorem d4_k7_ok : DivOK3 hm hd_4_k7 7 d4_k7 := by
  have hraw : DivOK3 hm hd_4_k7 7 (mulLayerSlice3 37 4 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d4_k3) (IntegerMachine.read PrimeAP.Q37LC.d4_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_4_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d4_k3) (IntegerMachine.read PrimeAP.Q37LC.d4_k4) (by simp) PrimeAP.Q37LB.d4_k3_ok PrimeAP.Q37LC.d4_k4_ok
  unfold d4_k7
  rw [d4_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 37 6 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d6_k3) (IntegerMachine.read PrimeAP.Q37LC.d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 37 6 7 0 2 false (IntegerMachine.read PrimeAP.Q37LB.d6_k3) (IntegerMachine.read PrimeAP.Q37LC.d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d6_k3) (IntegerMachine.read PrimeAP.Q37LC.d6_k4) (by simp) PrimeAP.Q37LB.d6_k3_ok PrimeAP.Q37LC.d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

private theorem hd_9_k7 : (9 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k7_val : {v : List ℕ // v = mulLayerSlice3 37 9 7 0 6 false (IntegerMachine.read PrimeAP.Q37LB.d9_k3) (IntegerMachine.read PrimeAP.Q37LC.d9_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k7 : List ℕ := d9_k7_val.val
theorem d9_k7_ok : DivOK3 hm hd_9_k7 7 d9_k7 := by
  have hraw : DivOK3 hm hd_9_k7 7 (mulLayerSlice3 37 9 7 0 6 false (IntegerMachine.read PrimeAP.Q37LB.d9_k3) (IntegerMachine.read PrimeAP.Q37LC.d9_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_9_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d9_k3) (IntegerMachine.read PrimeAP.Q37LC.d9_k4) (by simp) PrimeAP.Q37LB.d9_k3_ok PrimeAP.Q37LC.d9_k4_ok
  unfold d9_k7
  rw [d9_k7_val.property]
  exact hraw

private theorem hd_12_k7 : (12 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k7_val : {v : List ℕ // v = mulLayerSlice3 37 12 7 0 4 false (IntegerMachine.read PrimeAP.Q37LB.d12_k3) (IntegerMachine.read PrimeAP.Q37LC.d12_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k7 : List ℕ := d12_k7_val.val
theorem d12_k7_ok : DivOK3 hm hd_12_k7 7 d12_k7 := by
  have hraw : DivOK3 hm hd_12_k7 7 (mulLayerSlice3 37 12 7 0 4 false (IntegerMachine.read PrimeAP.Q37LB.d12_k3) (IntegerMachine.read PrimeAP.Q37LC.d12_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_12_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d12_k3) (IntegerMachine.read PrimeAP.Q37LC.d12_k4) (by simp) PrimeAP.Q37LB.d12_k3_ok PrimeAP.Q37LC.d12_k4_ok
  unfold d12_k7
  rw [d12_k7_val.property]
  exact hraw

private theorem hd_18_k7 : (18 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k7_val : {v : List ℕ // v = mulLayerSlice3 37 18 7 0 6 false (IntegerMachine.read PrimeAP.Q37LB.d18_k3) (IntegerMachine.read PrimeAP.Q37LC.d18_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k7 : List ℕ := d18_k7_val.val
theorem d18_k7_ok : DivOK3 hm hd_18_k7 7 d18_k7 := by
  have hraw : DivOK3 hm hd_18_k7 7 (mulLayerSlice3 37 18 7 0 6 false (IntegerMachine.read PrimeAP.Q37LB.d18_k3) (IntegerMachine.read PrimeAP.Q37LC.d18_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_18_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d18_k3) (IntegerMachine.read PrimeAP.Q37LC.d18_k4) (by simp) PrimeAP.Q37LB.d18_k3_ok PrimeAP.Q37LC.d18_k4_ok
  unfold d18_k7
  rw [d18_k7_val.property]
  exact hraw

private theorem hd_36_k7 : (36 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d36_k7_val : {v : List ℕ // v = mulLayerSlice3 37 36 7 0 12 false (IntegerMachine.read PrimeAP.Q37LB.d36_k3) (IntegerMachine.read PrimeAP.Q37LC.d36_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d36_k7 : List ℕ := d36_k7_val.val
theorem d36_k7_ok : DivOK3 hm hd_36_k7 7 d36_k7 := by
  have hraw : DivOK3 hm hd_36_k7 7 (mulLayerSlice3 37 36 7 0 12 false (IntegerMachine.read PrimeAP.Q37LB.d36_k3) (IntegerMachine.read PrimeAP.Q37LC.d36_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_36_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q37LB.d36_k3) (IntegerMachine.read PrimeAP.Q37LC.d36_k4) (by simp) PrimeAP.Q37LB.d36_k3_ok PrimeAP.Q37LC.d36_k4_ok
  unfold d36_k7
  rw [d36_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (4, d4_k7), (6, d6_k7), (9, d9_k7), (12, d12_k7), (18, d18_k7), (36, d36_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 37 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d4_k7_ok
  · exact d6_k7_ok
  · exact d9_k7_ok
  · exact d12_k7_ok
  · exact d18_k7_ok
  · exact d36_k7_ok

end PrimeAP.Q37LD
