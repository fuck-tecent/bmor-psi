import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LB

namespace PrimeAP.Q5LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 5 := by decide

private theorem divs_cases : ∀ d : Fin 5, d.val ∣ size 5 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 5 1 5 0 1 false (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 5 1 5 0 1 false (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (by simp) PrimeAP.Q5LA.d1_k2_ok PrimeAP.Q5LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 5 2 5 0 1 false (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 5 2 5 0 1 false (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (by simp) PrimeAP.Q5LA.d2_k2_ok PrimeAP.Q5LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_4_k5 : (4 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k5_val : {v : List ℕ // v = mulLayerSlice3 5 4 5 0 2 false (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k5 : List ℕ := d4_k5_val.val
theorem d4_k5_ok : DivOK3 hm hd_4_k5 5 d4_k5 := by
  have hraw : DivOK3 hm hd_4_k5 5 (mulLayerSlice3 5 4 5 0 2 false (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LB.d4_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_4_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (by simp) PrimeAP.Q5LA.d4_k2_ok PrimeAP.Q5LB.d4_k3_ok
  unfold d4_k5
  rw [d4_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (4, d4_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 5 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d4_k5_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 5 1 6 0 1 true (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 5 1 6 0 1 true (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (fun _ => rfl) PrimeAP.Q5LB.d1_k3_ok PrimeAP.Q5LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 5 2 6 0 1 true (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 5 2 6 0 1 true (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (fun _ => rfl) PrimeAP.Q5LB.d2_k3_ok PrimeAP.Q5LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_4_k6 : (4 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k6_val : {v : List ℕ // v = mulLayerSlice3 5 4 6 0 2 true (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k6 : List ℕ := d4_k6_val.val
theorem d4_k6_ok : DivOK3 hm hd_4_k6 6 d4_k6 := by
  have hraw : DivOK3 hm hd_4_k6 6 (mulLayerSlice3 5 4 6 0 2 true (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_4_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (fun _ => rfl) PrimeAP.Q5LB.d4_k3_ok PrimeAP.Q5LB.d4_k3_ok
  unfold d4_k6
  rw [d4_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (4, d4_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 5 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d4_k6_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 5 1 7 0 1 false (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 5 1 7 0 1 false (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LB.d1_k3) (IntegerMachine.read PrimeAP.Q5LB.d1_k4) (by simp) PrimeAP.Q5LB.d1_k3_ok PrimeAP.Q5LB.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 5 2 7 0 1 false (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 5 2 7 0 1 false (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LB.d2_k3) (IntegerMachine.read PrimeAP.Q5LB.d2_k4) (by simp) PrimeAP.Q5LB.d2_k3_ok PrimeAP.Q5LB.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_4_k7 : (4 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k7_val : {v : List ℕ // v = mulLayerSlice3 5 4 7 0 2 false (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k7 : List ℕ := d4_k7_val.val
theorem d4_k7_ok : DivOK3 hm hd_4_k7 7 d4_k7 := by
  have hraw : DivOK3 hm hd_4_k7 7 (mulLayerSlice3 5 4 7 0 2 false (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_4_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q5LB.d4_k3) (IntegerMachine.read PrimeAP.Q5LB.d4_k4) (by simp) PrimeAP.Q5LB.d4_k3_ok PrimeAP.Q5LB.d4_k4_ok
  unfold d4_k7
  rw [d4_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (4, d4_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 5 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d4_k7_ok

end PrimeAP.Q5LC
