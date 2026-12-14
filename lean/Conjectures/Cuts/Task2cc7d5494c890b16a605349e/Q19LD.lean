import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LC

namespace PrimeAP.Q19LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 19 := by decide

private theorem divs_cases : ∀ d : Fin 19, d.val ∣ size 19 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 9 ∨ d.val = 18 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 19 1 5 0 1 false (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 19 1 5 0 1 false (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d1_k2) (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (by simp) PrimeAP.Q19LA.d1_k2_ok PrimeAP.Q19LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 19 2 5 0 1 false (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 19 2 5 0 1 false (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d2_k2) (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (by simp) PrimeAP.Q19LA.d2_k2_ok PrimeAP.Q19LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 19 3 5 0 2 false (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 19 3 5 0 2 false (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LB.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d3_k2) (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (by simp) PrimeAP.Q19LA.d3_k2_ok PrimeAP.Q19LB.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 19 6 5 0 2 false (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 19 6 5 0 2 false (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LB.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d6_k2) (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (by simp) PrimeAP.Q19LA.d6_k2_ok PrimeAP.Q19LB.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

private theorem hd_9_k5 : (9 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k5_val : {v : List ℕ // v = mulLayerSlice3 19 9 5 0 6 false (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LB.d9_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k5 : List ℕ := d9_k5_val.val
theorem d9_k5_ok : DivOK3 hm hd_9_k5 5 d9_k5 := by
  have hraw : DivOK3 hm hd_9_k5 5 (mulLayerSlice3 19 9 5 0 6 false (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LB.d9_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_9_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d9_k2) (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (by simp) PrimeAP.Q19LA.d9_k2_ok PrimeAP.Q19LB.d9_k3_ok
  unfold d9_k5
  rw [d9_k5_val.property]
  exact hraw

private theorem hd_18_k5 : (18 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k5_val : {v : List ℕ // v = mulLayerSlice3 19 18 5 0 6 false (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LB.d18_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k5 : List ℕ := d18_k5_val.val
theorem d18_k5_ok : DivOK3 hm hd_18_k5 5 d18_k5 := by
  have hraw : DivOK3 hm hd_18_k5 5 (mulLayerSlice3 19 18 5 0 6 false (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LB.d18_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_18_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LA.d18_k2) (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (by simp) PrimeAP.Q19LA.d18_k2_ok PrimeAP.Q19LB.d18_k3_ok
  unfold d18_k5
  rw [d18_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (6, d6_k5), (9, d9_k5), (18, d18_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 19 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d6_k5_ok
  · exact d9_k5_ok
  · exact d18_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 19 1 7 0 1 false (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 19 1 7 0 1 false (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d1_k3) (IntegerMachine.read PrimeAP.Q19LC.d1_k4) (by simp) PrimeAP.Q19LB.d1_k3_ok PrimeAP.Q19LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 19 2 7 0 1 false (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 19 2 7 0 1 false (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d2_k3) (IntegerMachine.read PrimeAP.Q19LC.d2_k4) (by simp) PrimeAP.Q19LB.d2_k3_ok PrimeAP.Q19LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 19 3 7 0 2 false (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LC.d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 19 3 7 0 2 false (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LC.d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d3_k3) (IntegerMachine.read PrimeAP.Q19LC.d3_k4) (by simp) PrimeAP.Q19LB.d3_k3_ok PrimeAP.Q19LC.d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 19 6 7 0 2 false (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LC.d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 19 6 7 0 2 false (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LC.d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d6_k3) (IntegerMachine.read PrimeAP.Q19LC.d6_k4) (by simp) PrimeAP.Q19LB.d6_k3_ok PrimeAP.Q19LC.d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

private theorem hd_9_k7 : (9 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k7_val : {v : List ℕ // v = mulLayerSlice3 19 9 7 0 6 false (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LC.d9_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k7 : List ℕ := d9_k7_val.val
theorem d9_k7_ok : DivOK3 hm hd_9_k7 7 d9_k7 := by
  have hraw : DivOK3 hm hd_9_k7 7 (mulLayerSlice3 19 9 7 0 6 false (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LC.d9_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_9_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d9_k3) (IntegerMachine.read PrimeAP.Q19LC.d9_k4) (by simp) PrimeAP.Q19LB.d9_k3_ok PrimeAP.Q19LC.d9_k4_ok
  unfold d9_k7
  rw [d9_k7_val.property]
  exact hraw

private theorem hd_18_k7 : (18 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k7_val : {v : List ℕ // v = mulLayerSlice3 19 18 7 0 6 false (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LC.d18_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k7 : List ℕ := d18_k7_val.val
theorem d18_k7_ok : DivOK3 hm hd_18_k7 7 d18_k7 := by
  have hraw : DivOK3 hm hd_18_k7 7 (mulLayerSlice3 19 18 7 0 6 false (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LC.d18_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_18_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q19LB.d18_k3) (IntegerMachine.read PrimeAP.Q19LC.d18_k4) (by simp) PrimeAP.Q19LB.d18_k3_ok PrimeAP.Q19LC.d18_k4_ok
  unfold d18_k7
  rw [d18_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (6, d6_k7), (9, d9_k7), (18, d18_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 19 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d6_k7_ok
  · exact d9_k7_ok
  · exact d18_k7_ok

end PrimeAP.Q19LD
