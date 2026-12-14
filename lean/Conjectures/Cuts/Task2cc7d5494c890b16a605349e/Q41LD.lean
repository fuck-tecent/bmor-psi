import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LC

namespace PrimeAP.Q41LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 41 := by decide

private theorem divs_cases : ∀ d : Fin 41, d.val ∣ size 41 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 ∨ d.val = 5 ∨ d.val = 8 ∨ d.val = 10 ∨ d.val = 20 ∨ d.val = 40 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 41 1 5 0 1 false (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 41 1 5 0 1 false (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d1_k2) (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (by simp) PrimeAP.Q41LA.d1_k2_ok PrimeAP.Q41LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 41 2 5 0 1 false (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 41 2 5 0 1 false (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d2_k2) (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (by simp) PrimeAP.Q41LA.d2_k2_ok PrimeAP.Q41LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_4_k5 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k5_val : {v : List ℕ // v = mulLayerSlice3 41 4 5 0 2 false (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k5 : List ℕ := d4_k5_val.val
theorem d4_k5_ok : DivOK3 hm hd_4_k5 5 d4_k5 := by
  have hraw : DivOK3 hm hd_4_k5 5 (mulLayerSlice3 41 4 5 0 2 false (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LB.d4_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_4_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d4_k2) (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (by simp) PrimeAP.Q41LA.d4_k2_ok PrimeAP.Q41LB.d4_k3_ok
  unfold d4_k5
  rw [d4_k5_val.property]
  exact hraw

private theorem hd_5_k5 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k5_val : {v : List ℕ // v = mulLayerSlice3 41 5 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k5 : List ℕ := d5_k5_val.val
theorem d5_k5_ok : DivOK3 hm hd_5_k5 5 d5_k5 := by
  have hraw : DivOK3 hm hd_5_k5 5 (mulLayerSlice3 41 5 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LB.d5_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_5_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d5_k2) (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (by simp) PrimeAP.Q41LA.d5_k2_ok PrimeAP.Q41LB.d5_k3_ok
  unfold d5_k5
  rw [d5_k5_val.property]
  exact hraw

private theorem hd_8_k5 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k5_val : {v : List ℕ // v = mulLayerSlice3 41 8 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LB.d8_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k5 : List ℕ := d8_k5_val.val
theorem d8_k5_ok : DivOK3 hm hd_8_k5 5 d8_k5 := by
  have hraw : DivOK3 hm hd_8_k5 5 (mulLayerSlice3 41 8 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LB.d8_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_8_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d8_k2) (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (by simp) PrimeAP.Q41LA.d8_k2_ok PrimeAP.Q41LB.d8_k3_ok
  unfold d8_k5
  rw [d8_k5_val.property]
  exact hraw

private theorem hd_10_k5 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k5_val : {v : List ℕ // v = mulLayerSlice3 41 10 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k5 : List ℕ := d10_k5_val.val
theorem d10_k5_ok : DivOK3 hm hd_10_k5 5 d10_k5 := by
  have hraw : DivOK3 hm hd_10_k5 5 (mulLayerSlice3 41 10 5 0 4 false (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LB.d10_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_10_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d10_k2) (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (by simp) PrimeAP.Q41LA.d10_k2_ok PrimeAP.Q41LB.d10_k3_ok
  unfold d10_k5
  rw [d10_k5_val.property]
  exact hraw

private theorem hd_20_k5 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k5_val : {v : List ℕ // v = mulLayerSlice3 41 20 5 0 8 false (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LB.d20_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k5 : List ℕ := d20_k5_val.val
theorem d20_k5_ok : DivOK3 hm hd_20_k5 5 d20_k5 := by
  have hraw : DivOK3 hm hd_20_k5 5 (mulLayerSlice3 41 20 5 0 8 false (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LB.d20_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_20_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d20_k2) (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (by simp) PrimeAP.Q41LA.d20_k2_ok PrimeAP.Q41LB.d20_k3_ok
  unfold d20_k5
  rw [d20_k5_val.property]
  exact hraw

private theorem hd_40_k5 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k5_val : {v : List ℕ // v = mulLayerKarat40 41 5 false (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LB.d40_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k5 : List ℕ := d40_k5_val.val
theorem d40_k5_ok : DivOK3 hm hd_40_k5 5 d40_k5 := by
  have hraw : DivOK3 hm hd_40_k5 5 (mulLayerKarat40 41 5 false (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LB.d40_k3)) :=
    mulLayerKarat40_divOK (a := 2) (b := 3) hm hd_40_k5 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LA.d40_k2) (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (by simp) PrimeAP.Q41LA.d40_k2_ok PrimeAP.Q41LB.d40_k3_ok
  unfold d40_k5
  rw [d40_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (4, d4_k5), (5, d5_k5), (8, d8_k5), (10, d10_k5), (20, d20_k5), (40, d40_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 41 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d4_k5_ok
  · exact d5_k5_ok
  · exact d8_k5_ok
  · exact d10_k5_ok
  · exact d20_k5_ok
  · exact d40_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 41 1 7 0 1 false (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 41 1 7 0 1 false (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d1_k3) (IntegerMachine.read PrimeAP.Q41LC.d1_k4) (by simp) PrimeAP.Q41LB.d1_k3_ok PrimeAP.Q41LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 41 2 7 0 1 false (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 41 2 7 0 1 false (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d2_k3) (IntegerMachine.read PrimeAP.Q41LC.d2_k4) (by simp) PrimeAP.Q41LB.d2_k3_ok PrimeAP.Q41LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_4_k7 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k7_val : {v : List ℕ // v = mulLayerSlice3 41 4 7 0 2 false (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LC.d4_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k7 : List ℕ := d4_k7_val.val
theorem d4_k7_ok : DivOK3 hm hd_4_k7 7 d4_k7 := by
  have hraw : DivOK3 hm hd_4_k7 7 (mulLayerSlice3 41 4 7 0 2 false (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LC.d4_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_4_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d4_k3) (IntegerMachine.read PrimeAP.Q41LC.d4_k4) (by simp) PrimeAP.Q41LB.d4_k3_ok PrimeAP.Q41LC.d4_k4_ok
  unfold d4_k7
  rw [d4_k7_val.property]
  exact hraw

private theorem hd_5_k7 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k7_val : {v : List ℕ // v = mulLayerSlice3 41 5 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LC.d5_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k7 : List ℕ := d5_k7_val.val
theorem d5_k7_ok : DivOK3 hm hd_5_k7 7 d5_k7 := by
  have hraw : DivOK3 hm hd_5_k7 7 (mulLayerSlice3 41 5 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LC.d5_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_5_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d5_k3) (IntegerMachine.read PrimeAP.Q41LC.d5_k4) (by simp) PrimeAP.Q41LB.d5_k3_ok PrimeAP.Q41LC.d5_k4_ok
  unfold d5_k7
  rw [d5_k7_val.property]
  exact hraw

private theorem hd_8_k7 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k7_val : {v : List ℕ // v = mulLayerSlice3 41 8 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LC.d8_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k7 : List ℕ := d8_k7_val.val
theorem d8_k7_ok : DivOK3 hm hd_8_k7 7 d8_k7 := by
  have hraw : DivOK3 hm hd_8_k7 7 (mulLayerSlice3 41 8 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LC.d8_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_8_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d8_k3) (IntegerMachine.read PrimeAP.Q41LC.d8_k4) (by simp) PrimeAP.Q41LB.d8_k3_ok PrimeAP.Q41LC.d8_k4_ok
  unfold d8_k7
  rw [d8_k7_val.property]
  exact hraw

private theorem hd_10_k7 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k7_val : {v : List ℕ // v = mulLayerSlice3 41 10 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LC.d10_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k7 : List ℕ := d10_k7_val.val
theorem d10_k7_ok : DivOK3 hm hd_10_k7 7 d10_k7 := by
  have hraw : DivOK3 hm hd_10_k7 7 (mulLayerSlice3 41 10 7 0 4 false (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LC.d10_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_10_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d10_k3) (IntegerMachine.read PrimeAP.Q41LC.d10_k4) (by simp) PrimeAP.Q41LB.d10_k3_ok PrimeAP.Q41LC.d10_k4_ok
  unfold d10_k7
  rw [d10_k7_val.property]
  exact hraw

private theorem hd_20_k7 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k7_val : {v : List ℕ // v = mulLayerSlice3 41 20 7 0 8 false (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LC.d20_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k7 : List ℕ := d20_k7_val.val
theorem d20_k7_ok : DivOK3 hm hd_20_k7 7 d20_k7 := by
  have hraw : DivOK3 hm hd_20_k7 7 (mulLayerSlice3 41 20 7 0 8 false (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LC.d20_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_20_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d20_k3) (IntegerMachine.read PrimeAP.Q41LC.d20_k4) (by simp) PrimeAP.Q41LB.d20_k3_ok PrimeAP.Q41LC.d20_k4_ok
  unfold d20_k7
  rw [d20_k7_val.property]
  exact hraw

private theorem hd_40_k7 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k7_val : {v : List ℕ // v = mulLayerKarat40 41 7 false (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LC.d40_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k7 : List ℕ := d40_k7_val.val
theorem d40_k7_ok : DivOK3 hm hd_40_k7 7 d40_k7 := by
  have hraw : DivOK3 hm hd_40_k7 7 (mulLayerKarat40 41 7 false (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LC.d40_k4)) :=
    mulLayerKarat40_divOK (a := 3) (b := 4) hm hd_40_k7 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q41LB.d40_k3) (IntegerMachine.read PrimeAP.Q41LC.d40_k4) (by simp) PrimeAP.Q41LB.d40_k3_ok PrimeAP.Q41LC.d40_k4_ok
  unfold d40_k7
  rw [d40_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (4, d4_k7), (5, d5_k7), (8, d8_k7), (10, d10_k7), (20, d20_k7), (40, d40_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 41 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d4_k7_ok
  · exact d5_k7_ok
  · exact d8_k7_ok
  · exact d10_k7_ok
  · exact d20_k7_ok
  · exact d40_k7_ok

end PrimeAP.Q41LD
