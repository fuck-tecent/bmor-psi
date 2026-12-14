import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LC

namespace PrimeAP.Q47LD
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

private theorem divs_cases : ∀ d : Fin 47, d.val ∣ size 47 → d.val = 1 ∨ d.val = 2 ∨ d.val = 23 ∨ d.val = 46 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 47 1 5 0 1 false (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 47 1 5 0 1 false (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (by simp) PrimeAP.Q47LA.d1_k2_ok PrimeAP.Q47LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 47 2 5 0 1 false (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 47 2 5 0 1 false (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (by simp) PrimeAP.Q47LA.d2_k2_ok PrimeAP.Q47LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_23_k5 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k5_val : {v : List ℕ // v = mulLayerKarat23 47 5 false (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LB.d23_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k5 : List ℕ := d23_k5_val.val
theorem d23_k5_ok : DivOK3 hm hd_23_k5 5 d23_k5 := by
  have hraw : DivOK3 hm hd_23_k5 5 (mulLayerKarat23 47 5 false (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LB.d23_k3)) :=
    mulLayerKarat23_divOK (a := 2) (b := 3) hm hd_23_k5 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (by simp) PrimeAP.Q47LA.d23_k2_ok PrimeAP.Q47LB.d23_k3_ok
  unfold d23_k5
  rw [d23_k5_val.property]
  exact hraw

private theorem hd_46_k5 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k5_val : {v : List ℕ // v = mulLayerKarat23 47 5 false (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LB.d46_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k5 : List ℕ := d46_k5_val.val
theorem d46_k5_ok : DivOK3 hm hd_46_k5 5 d46_k5 := by
  have hraw : DivOK3 hm hd_46_k5 5 (mulLayerKarat23 47 5 false (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LB.d46_k3)) :=
    mulLayerKarat23_divOK (a := 2) (b := 3) hm hd_46_k5 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (by simp) PrimeAP.Q47LA.d46_k2_ok PrimeAP.Q47LB.d46_k3_ok
  unfold d46_k5
  rw [d46_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (23, d23_k5), (46, d46_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d23_k5_ok
  · exact d46_k5_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 47 1 7 0 1 false (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LC.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 47 1 7 0 1 false (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LC.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LC.d1_k4) (by simp) PrimeAP.Q47LB.d1_k3_ok PrimeAP.Q47LC.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 47 2 7 0 1 false (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LC.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 47 2 7 0 1 false (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LC.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LC.d2_k4) (by simp) PrimeAP.Q47LB.d2_k3_ok PrimeAP.Q47LC.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_23_k7 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k7_val : {v : List ℕ // v = mulLayerKarat23 47 7 false (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LC.d23_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k7 : List ℕ := d23_k7_val.val
theorem d23_k7_ok : DivOK3 hm hd_23_k7 7 d23_k7 := by
  have hraw : DivOK3 hm hd_23_k7 7 (mulLayerKarat23 47 7 false (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LC.d23_k4)) :=
    mulLayerKarat23_divOK (a := 3) (b := 4) hm hd_23_k7 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LC.d23_k4) (by simp) PrimeAP.Q47LB.d23_k3_ok PrimeAP.Q47LC.d23_k4_ok
  unfold d23_k7
  rw [d23_k7_val.property]
  exact hraw

private theorem hd_46_k7 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k7_val : {v : List ℕ // v = mulLayerKarat23 47 7 false (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LC.d46_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k7 : List ℕ := d46_k7_val.val
theorem d46_k7_ok : DivOK3 hm hd_46_k7 7 d46_k7 := by
  have hraw : DivOK3 hm hd_46_k7 7 (mulLayerKarat23 47 7 false (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LC.d46_k4)) :=
    mulLayerKarat23_divOK (a := 3) (b := 4) hm hd_46_k7 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LC.d46_k4) (by simp) PrimeAP.Q47LB.d46_k3_ok PrimeAP.Q47LC.d46_k4_ok
  unfold d46_k7
  rw [d46_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (23, d23_k7), (46, d46_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d23_k7_ok
  · exact d46_k7_ok

end PrimeAP.Q47LD
