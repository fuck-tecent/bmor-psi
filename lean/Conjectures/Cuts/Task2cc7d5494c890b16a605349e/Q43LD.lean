import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LC

namespace PrimeAP.Q43LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 43 := by decide

private theorem divs_cases : ∀ d : Fin 43, d.val ∣ size 43 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 21 ∨ d.val = 42 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 43 1 5 0 1 false (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 43 1 5 0 1 false (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d1_k2) (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (by simp) PrimeAP.Q43LA.d1_k2_ok PrimeAP.Q43LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 43 2 5 0 1 false (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 43 2 5 0 1 false (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d2_k2) (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (by simp) PrimeAP.Q43LA.d2_k2_ok PrimeAP.Q43LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 43 3 5 0 2 false (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 43 3 5 0 2 false (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LB.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d3_k2) (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (by simp) PrimeAP.Q43LA.d3_k2_ok PrimeAP.Q43LB.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 43 6 5 0 2 false (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 43 6 5 0 2 false (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LB.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d6_k2) (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (by simp) PrimeAP.Q43LA.d6_k2_ok PrimeAP.Q43LB.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

private theorem hd_7_k5 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k5_val : {v : List ℕ // v = mulLayerSlice3 43 7 5 0 6 false (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LB.d7_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k5 : List ℕ := d7_k5_val.val
theorem d7_k5_ok : DivOK3 hm hd_7_k5 5 d7_k5 := by
  have hraw : DivOK3 hm hd_7_k5 5 (mulLayerSlice3 43 7 5 0 6 false (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LB.d7_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_7_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d7_k2) (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (by simp) PrimeAP.Q43LA.d7_k2_ok PrimeAP.Q43LB.d7_k3_ok
  unfold d7_k5
  rw [d7_k5_val.property]
  exact hraw

private theorem hd_14_k5 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k5_val : {v : List ℕ // v = mulLayerSlice3 43 14 5 0 6 false (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LB.d14_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k5 : List ℕ := d14_k5_val.val
theorem d14_k5_ok : DivOK3 hm hd_14_k5 5 d14_k5 := by
  have hraw : DivOK3 hm hd_14_k5 5 (mulLayerSlice3 43 14 5 0 6 false (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LB.d14_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_14_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d14_k2) (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (by simp) PrimeAP.Q43LA.d14_k2_ok PrimeAP.Q43LB.d14_k3_ok
  unfold d14_k5
  rw [d14_k5_val.property]
  exact hraw

private theorem hd_21_k5 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k5_val : {v : List ℕ // v = mulLayerSlice3 43 21 5 0 12 false (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LB.d21_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k5 : List ℕ := d21_k5_val.val
theorem d21_k5_ok : DivOK3 hm hd_21_k5 5 d21_k5 := by
  have hraw : DivOK3 hm hd_21_k5 5 (mulLayerSlice3 43 21 5 0 12 false (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LB.d21_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_21_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d21_k2) (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (by simp) PrimeAP.Q43LA.d21_k2_ok PrimeAP.Q43LB.d21_k3_ok
  unfold d21_k5
  rw [d21_k5_val.property]
  exact hraw

private theorem hd_42_k5 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k5_val : {v : List ℕ // v = mulLayerSlice3 43 42 5 0 12 false (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LB.d42_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k5 : List ℕ := d42_k5_val.val
theorem d42_k5_ok : DivOK3 hm hd_42_k5 5 d42_k5 := by
  have hraw : DivOK3 hm hd_42_k5 5 (mulLayerSlice3 43 42 5 0 12 false (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LB.d42_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_42_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LA.d42_k2) (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (by simp) PrimeAP.Q43LA.d42_k2_ok PrimeAP.Q43LB.d42_k3_ok
  unfold d42_k5
  rw [d42_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (6, d6_k5), (7, d7_k5), (14, d14_k5), (21, d21_k5), (42, d42_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d6_k5_ok
  · exact d7_k5_ok
  · exact d14_k5_ok
  · exact d21_k5_ok
  · exact d42_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 43 1 7 0 1 false (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 43 1 7 0 1 false (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d1_k3) (IntegerMachine.read PrimeAP.Q43LC.d1_k4) (by simp) PrimeAP.Q43LB.d1_k3_ok PrimeAP.Q43LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 43 2 7 0 1 false (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 43 2 7 0 1 false (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d2_k3) (IntegerMachine.read PrimeAP.Q43LC.d2_k4) (by simp) PrimeAP.Q43LB.d2_k3_ok PrimeAP.Q43LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 43 3 7 0 2 false (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LC.d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 43 3 7 0 2 false (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LC.d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d3_k3) (IntegerMachine.read PrimeAP.Q43LC.d3_k4) (by simp) PrimeAP.Q43LB.d3_k3_ok PrimeAP.Q43LC.d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 43 6 7 0 2 false (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LC.d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 43 6 7 0 2 false (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LC.d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d6_k3) (IntegerMachine.read PrimeAP.Q43LC.d6_k4) (by simp) PrimeAP.Q43LB.d6_k3_ok PrimeAP.Q43LC.d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

private theorem hd_7_k7 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k7_val : {v : List ℕ // v = mulLayerSlice3 43 7 7 0 6 false (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LC.d7_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k7 : List ℕ := d7_k7_val.val
theorem d7_k7_ok : DivOK3 hm hd_7_k7 7 d7_k7 := by
  have hraw : DivOK3 hm hd_7_k7 7 (mulLayerSlice3 43 7 7 0 6 false (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LC.d7_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_7_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d7_k3) (IntegerMachine.read PrimeAP.Q43LC.d7_k4) (by simp) PrimeAP.Q43LB.d7_k3_ok PrimeAP.Q43LC.d7_k4_ok
  unfold d7_k7
  rw [d7_k7_val.property]
  exact hraw

private theorem hd_14_k7 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k7_val : {v : List ℕ // v = mulLayerSlice3 43 14 7 0 6 false (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LC.d14_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k7 : List ℕ := d14_k7_val.val
theorem d14_k7_ok : DivOK3 hm hd_14_k7 7 d14_k7 := by
  have hraw : DivOK3 hm hd_14_k7 7 (mulLayerSlice3 43 14 7 0 6 false (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LC.d14_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_14_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d14_k3) (IntegerMachine.read PrimeAP.Q43LC.d14_k4) (by simp) PrimeAP.Q43LB.d14_k3_ok PrimeAP.Q43LC.d14_k4_ok
  unfold d14_k7
  rw [d14_k7_val.property]
  exact hraw

private theorem hd_21_k7 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k7_val : {v : List ℕ // v = mulLayerSlice3 43 21 7 0 12 false (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LC.d21_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k7 : List ℕ := d21_k7_val.val
theorem d21_k7_ok : DivOK3 hm hd_21_k7 7 d21_k7 := by
  have hraw : DivOK3 hm hd_21_k7 7 (mulLayerSlice3 43 21 7 0 12 false (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LC.d21_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_21_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d21_k3) (IntegerMachine.read PrimeAP.Q43LC.d21_k4) (by simp) PrimeAP.Q43LB.d21_k3_ok PrimeAP.Q43LC.d21_k4_ok
  unfold d21_k7
  rw [d21_k7_val.property]
  exact hraw

private theorem hd_42_k7 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k7_val : {v : List ℕ // v = mulLayerSlice3 43 42 7 0 12 false (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LC.d42_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k7 : List ℕ := d42_k7_val.val
theorem d42_k7_ok : DivOK3 hm hd_42_k7 7 d42_k7 := by
  have hraw : DivOK3 hm hd_42_k7 7 (mulLayerSlice3 43 42 7 0 12 false (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LC.d42_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_42_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q43LB.d42_k3) (IntegerMachine.read PrimeAP.Q43LC.d42_k4) (by simp) PrimeAP.Q43LB.d42_k3_ok PrimeAP.Q43LC.d42_k4_ok
  unfold d42_k7
  rw [d42_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (6, d6_k7), (7, d7_k7), (14, d14_k7), (21, d21_k7), (42, d42_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d6_k7_ok
  · exact d7_k7_ok
  · exact d14_k7_ok
  · exact d21_k7_ok
  · exact d42_k7_ok

end PrimeAP.Q43LD
