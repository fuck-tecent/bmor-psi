import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q13LC

namespace PrimeAP.Q13LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 13 := by decide

private theorem divs_cases : ∀ d : Fin 13, d.val ∣ size 13 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 12 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 13 1 5 0 1 false (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 13 1 5 0 1 false (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d1_k2) (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (by simp) PrimeAP.Q13LA.d1_k2_ok PrimeAP.Q13LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 13 2 5 0 1 false (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 13 2 5 0 1 false (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d2_k2) (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (by simp) PrimeAP.Q13LA.d2_k2_ok PrimeAP.Q13LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 13 3 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 13 3 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LB.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d3_k2) (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (by simp) PrimeAP.Q13LA.d3_k2_ok PrimeAP.Q13LB.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_4_k5 : (4 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k5_val : {v : List ℕ // v = mulLayerSlice3 13 4 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k5 : List ℕ := d4_k5_val.val
theorem d4_k5_ok : DivOK3 hm hd_4_k5 5 d4_k5 := by
  have hraw : DivOK3 hm hd_4_k5 5 (mulLayerSlice3 13 4 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LB.d4_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_4_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d4_k2) (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (by simp) PrimeAP.Q13LA.d4_k2_ok PrimeAP.Q13LB.d4_k3_ok
  unfold d4_k5
  rw [d4_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 13 6 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 13 6 5 0 2 false (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LB.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d6_k2) (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (by simp) PrimeAP.Q13LA.d6_k2_ok PrimeAP.Q13LB.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

private theorem hd_12_k5 : (12 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k5_val : {v : List ℕ // v = mulLayerSlice3 13 12 5 0 4 false (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LB.d12_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k5 : List ℕ := d12_k5_val.val
theorem d12_k5_ok : DivOK3 hm hd_12_k5 5 d12_k5 := by
  have hraw : DivOK3 hm hd_12_k5 5 (mulLayerSlice3 13 12 5 0 4 false (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LB.d12_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_12_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LA.d12_k2) (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (by simp) PrimeAP.Q13LA.d12_k2_ok PrimeAP.Q13LB.d12_k3_ok
  unfold d12_k5
  rw [d12_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (4, d4_k5), (6, d6_k5), (12, d12_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 13 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d4_k5_ok
  · exact d6_k5_ok
  · exact d12_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 13 1 7 0 1 false (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 13 1 7 0 1 false (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d1_k3) (IntegerMachine.read PrimeAP.Q13LC.d1_k4) (by simp) PrimeAP.Q13LB.d1_k3_ok PrimeAP.Q13LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 13 2 7 0 1 false (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 13 2 7 0 1 false (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d2_k3) (IntegerMachine.read PrimeAP.Q13LC.d2_k4) (by simp) PrimeAP.Q13LB.d2_k3_ok PrimeAP.Q13LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 13 3 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LC.d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 13 3 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LC.d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d3_k3) (IntegerMachine.read PrimeAP.Q13LC.d3_k4) (by simp) PrimeAP.Q13LB.d3_k3_ok PrimeAP.Q13LC.d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_4_k7 : (4 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k7_val : {v : List ℕ // v = mulLayerSlice3 13 4 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LC.d4_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k7 : List ℕ := d4_k7_val.val
theorem d4_k7_ok : DivOK3 hm hd_4_k7 7 d4_k7 := by
  have hraw : DivOK3 hm hd_4_k7 7 (mulLayerSlice3 13 4 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LC.d4_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_4_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d4_k3) (IntegerMachine.read PrimeAP.Q13LC.d4_k4) (by simp) PrimeAP.Q13LB.d4_k3_ok PrimeAP.Q13LC.d4_k4_ok
  unfold d4_k7
  rw [d4_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 13 6 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LC.d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 13 6 7 0 2 false (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LC.d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d6_k3) (IntegerMachine.read PrimeAP.Q13LC.d6_k4) (by simp) PrimeAP.Q13LB.d6_k3_ok PrimeAP.Q13LC.d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

private theorem hd_12_k7 : (12 : ℕ) ∣ size 13 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k7_val : {v : List ℕ // v = mulLayerSlice3 13 12 7 0 4 false (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LC.d12_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k7 : List ℕ := d12_k7_val.val
theorem d12_k7_ok : DivOK3 hm hd_12_k7 7 d12_k7 := by
  have hraw : DivOK3 hm hd_12_k7 7 (mulLayerSlice3 13 12 7 0 4 false (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LC.d12_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_12_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q13LB.d12_k3) (IntegerMachine.read PrimeAP.Q13LC.d12_k4) (by simp) PrimeAP.Q13LB.d12_k3_ok PrimeAP.Q13LC.d12_k4_ok
  unfold d12_k7
  rw [d12_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (4, d4_k7), (6, d6_k7), (12, d12_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 13 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d4_k7_ok
  · exact d6_k7_ok
  · exact d12_k7_ok

end PrimeAP.Q13LD
