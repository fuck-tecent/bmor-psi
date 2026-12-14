import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LC

namespace PrimeAP.Q23LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 23 := by decide

private theorem divs_cases : ∀ d : Fin 23, d.val ∣ size 23 → d.val = 1 ∨ d.val = 2 ∨ d.val = 11 ∨ d.val = 22 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 23 1 5 0 1 false (IntegerMachine.read PrimeAP.Q23LA.d1_k2) (IntegerMachine.read PrimeAP.Q23LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 23 1 5 0 1 false (IntegerMachine.read PrimeAP.Q23LA.d1_k2) (IntegerMachine.read PrimeAP.Q23LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LA.d1_k2) (IntegerMachine.read PrimeAP.Q23LB.d1_k3) (by simp) PrimeAP.Q23LA.d1_k2_ok PrimeAP.Q23LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 23 2 5 0 1 false (IntegerMachine.read PrimeAP.Q23LA.d2_k2) (IntegerMachine.read PrimeAP.Q23LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 23 2 5 0 1 false (IntegerMachine.read PrimeAP.Q23LA.d2_k2) (IntegerMachine.read PrimeAP.Q23LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LA.d2_k2) (IntegerMachine.read PrimeAP.Q23LB.d2_k3) (by simp) PrimeAP.Q23LA.d2_k2_ok PrimeAP.Q23LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_11_k5 : (11 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d11_k5_val : {v : List ℕ // v = mulLayerSlice3 23 11 5 0 10 false (IntegerMachine.read PrimeAP.Q23LA.d11_k2) (IntegerMachine.read PrimeAP.Q23LB.d11_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d11_k5 : List ℕ := d11_k5_val.val
theorem d11_k5_ok : DivOK3 hm hd_11_k5 5 d11_k5 := by
  have hraw : DivOK3 hm hd_11_k5 5 (mulLayerSlice3 23 11 5 0 10 false (IntegerMachine.read PrimeAP.Q23LA.d11_k2) (IntegerMachine.read PrimeAP.Q23LB.d11_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_11_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LA.d11_k2) (IntegerMachine.read PrimeAP.Q23LB.d11_k3) (by simp) PrimeAP.Q23LA.d11_k2_ok PrimeAP.Q23LB.d11_k3_ok
  unfold d11_k5
  rw [d11_k5_val.property]
  exact hraw

private theorem hd_22_k5 : (22 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d22_k5_val : {v : List ℕ // v = mulLayerSlice3 23 22 5 0 10 false (IntegerMachine.read PrimeAP.Q23LA.d22_k2) (IntegerMachine.read PrimeAP.Q23LB.d22_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d22_k5 : List ℕ := d22_k5_val.val
theorem d22_k5_ok : DivOK3 hm hd_22_k5 5 d22_k5 := by
  have hraw : DivOK3 hm hd_22_k5 5 (mulLayerSlice3 23 22 5 0 10 false (IntegerMachine.read PrimeAP.Q23LA.d22_k2) (IntegerMachine.read PrimeAP.Q23LB.d22_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_22_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LA.d22_k2) (IntegerMachine.read PrimeAP.Q23LB.d22_k3) (by simp) PrimeAP.Q23LA.d22_k2_ok PrimeAP.Q23LB.d22_k3_ok
  unfold d22_k5
  rw [d22_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (11, d11_k5), (22, d22_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 23 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d11_k5_ok
  · exact d22_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 23 1 7 0 1 false (IntegerMachine.read PrimeAP.Q23LB.d1_k3) (IntegerMachine.read PrimeAP.Q23LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 23 1 7 0 1 false (IntegerMachine.read PrimeAP.Q23LB.d1_k3) (IntegerMachine.read PrimeAP.Q23LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LB.d1_k3) (IntegerMachine.read PrimeAP.Q23LC.d1_k4) (by simp) PrimeAP.Q23LB.d1_k3_ok PrimeAP.Q23LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 23 2 7 0 1 false (IntegerMachine.read PrimeAP.Q23LB.d2_k3) (IntegerMachine.read PrimeAP.Q23LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 23 2 7 0 1 false (IntegerMachine.read PrimeAP.Q23LB.d2_k3) (IntegerMachine.read PrimeAP.Q23LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LB.d2_k3) (IntegerMachine.read PrimeAP.Q23LC.d2_k4) (by simp) PrimeAP.Q23LB.d2_k3_ok PrimeAP.Q23LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_11_k7 : (11 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d11_k7_val : {v : List ℕ // v = mulLayerSlice3 23 11 7 0 10 false (IntegerMachine.read PrimeAP.Q23LB.d11_k3) (IntegerMachine.read PrimeAP.Q23LC.d11_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d11_k7 : List ℕ := d11_k7_val.val
theorem d11_k7_ok : DivOK3 hm hd_11_k7 7 d11_k7 := by
  have hraw : DivOK3 hm hd_11_k7 7 (mulLayerSlice3 23 11 7 0 10 false (IntegerMachine.read PrimeAP.Q23LB.d11_k3) (IntegerMachine.read PrimeAP.Q23LC.d11_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_11_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LB.d11_k3) (IntegerMachine.read PrimeAP.Q23LC.d11_k4) (by simp) PrimeAP.Q23LB.d11_k3_ok PrimeAP.Q23LC.d11_k4_ok
  unfold d11_k7
  rw [d11_k7_val.property]
  exact hraw

private theorem hd_22_k7 : (22 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d22_k7_val : {v : List ℕ // v = mulLayerSlice3 23 22 7 0 10 false (IntegerMachine.read PrimeAP.Q23LB.d22_k3) (IntegerMachine.read PrimeAP.Q23LC.d22_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d22_k7 : List ℕ := d22_k7_val.val
theorem d22_k7_ok : DivOK3 hm hd_22_k7 7 d22_k7 := by
  have hraw : DivOK3 hm hd_22_k7 7 (mulLayerSlice3 23 22 7 0 10 false (IntegerMachine.read PrimeAP.Q23LB.d22_k3) (IntegerMachine.read PrimeAP.Q23LC.d22_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_22_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q23LB.d22_k3) (IntegerMachine.read PrimeAP.Q23LC.d22_k4) (by simp) PrimeAP.Q23LB.d22_k3_ok PrimeAP.Q23LC.d22_k4_ok
  unfold d22_k7
  rw [d22_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (11, d11_k7), (22, d22_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 23 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d11_k7_ok
  · exact d22_k7_ok

end PrimeAP.Q23LD
