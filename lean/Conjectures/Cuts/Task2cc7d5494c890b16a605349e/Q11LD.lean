import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LC

namespace PrimeAP.Q11LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 11 := by decide

private theorem divs_cases : ∀ d : Fin 11, d.val ∣ size 11 → d.val = 1 ∨ d.val = 2 ∨ d.val = 5 ∨ d.val = 10 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 11 1 5 0 1 false (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 11 1 5 0 1 false (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (by simp) PrimeAP.Q11LA.d1_k2_ok PrimeAP.Q11LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 11 2 5 0 1 false (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 11 2 5 0 1 false (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (by simp) PrimeAP.Q11LA.d2_k2_ok PrimeAP.Q11LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_5_k5 : (5 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k5_val : {v : List ℕ // v = mulLayerSlice3 11 5 5 0 4 false (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k5 : List ℕ := d5_k5_val.val
theorem d5_k5_ok : DivOK3 hm hd_5_k5 5 d5_k5 := by
  have hraw : DivOK3 hm hd_5_k5 5 (mulLayerSlice3 11 5 5 0 4 false (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LB.d5_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_5_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (by simp) PrimeAP.Q11LA.d5_k2_ok PrimeAP.Q11LB.d5_k3_ok
  unfold d5_k5
  rw [d5_k5_val.property]
  exact hraw

private theorem hd_10_k5 : (10 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k5_val : {v : List ℕ // v = mulLayerSlice3 11 10 5 0 4 false (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k5 : List ℕ := d10_k5_val.val
theorem d10_k5_ok : DivOK3 hm hd_10_k5 5 d10_k5 := by
  have hraw : DivOK3 hm hd_10_k5 5 (mulLayerSlice3 11 10 5 0 4 false (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LB.d10_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_10_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (by simp) PrimeAP.Q11LA.d10_k2_ok PrimeAP.Q11LB.d10_k3_ok
  unfold d10_k5
  rw [d10_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (5, d5_k5), (10, d10_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 11 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d5_k5_ok
  · exact d10_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 11 1 7 0 1 false (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 11 1 7 0 1 false (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LC.d1_k4) (by simp) PrimeAP.Q11LB.d1_k3_ok PrimeAP.Q11LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 11 2 7 0 1 false (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 11 2 7 0 1 false (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LC.d2_k4) (by simp) PrimeAP.Q11LB.d2_k3_ok PrimeAP.Q11LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_5_k7 : (5 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k7_val : {v : List ℕ // v = mulLayerSlice3 11 5 7 0 4 false (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LC.d5_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k7 : List ℕ := d5_k7_val.val
theorem d5_k7_ok : DivOK3 hm hd_5_k7 7 d5_k7 := by
  have hraw : DivOK3 hm hd_5_k7 7 (mulLayerSlice3 11 5 7 0 4 false (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LC.d5_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_5_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LC.d5_k4) (by simp) PrimeAP.Q11LB.d5_k3_ok PrimeAP.Q11LC.d5_k4_ok
  unfold d5_k7
  rw [d5_k7_val.property]
  exact hraw

private theorem hd_10_k7 : (10 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k7_val : {v : List ℕ // v = mulLayerSlice3 11 10 7 0 4 false (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LC.d10_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k7 : List ℕ := d10_k7_val.val
theorem d10_k7_ok : DivOK3 hm hd_10_k7 7 d10_k7 := by
  have hraw : DivOK3 hm hd_10_k7 7 (mulLayerSlice3 11 10 7 0 4 false (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LC.d10_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_10_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LC.d10_k4) (by simp) PrimeAP.Q11LB.d10_k3_ok PrimeAP.Q11LC.d10_k4_ok
  unfold d10_k7
  rw [d10_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (5, d5_k7), (10, d10_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 11 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d5_k7_ok
  · exact d10_k7_ok

end PrimeAP.Q11LD
