import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LB

namespace PrimeAP.Q11LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 11 := by decide

private theorem divs_cases : ∀ d : Fin 11, d.val ∣ size 11 → d.val = 1 ∨ d.val = 2 ∨ d.val = 5 ∨ d.val = 10 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 11 1 4 0 1 true (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 11 1 4 0 1 true (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (IntegerMachine.read PrimeAP.Q11LA.d1_k2) (fun _ => rfl) PrimeAP.Q11LA.d1_k2_ok PrimeAP.Q11LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 11 2 4 0 1 true (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 11 2 4 0 1 true (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (IntegerMachine.read PrimeAP.Q11LA.d2_k2) (fun _ => rfl) PrimeAP.Q11LA.d2_k2_ok PrimeAP.Q11LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_5_k4 : (5 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k4_val : {v : List ℕ // v = mulLayerSlice3 11 5 4 0 4 true (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LA.d5_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k4 : List ℕ := d5_k4_val.val
theorem d5_k4_ok : DivOK3 hm hd_5_k4 4 d5_k4 := by
  have hraw : DivOK3 hm hd_5_k4 4 (mulLayerSlice3 11 5 4 0 4 true (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LA.d5_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_5_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (IntegerMachine.read PrimeAP.Q11LA.d5_k2) (fun _ => rfl) PrimeAP.Q11LA.d5_k2_ok PrimeAP.Q11LA.d5_k2_ok
  unfold d5_k4
  rw [d5_k4_val.property]
  exact hraw

private theorem hd_10_k4 : (10 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k4_val : {v : List ℕ // v = mulLayerSlice3 11 10 4 0 4 true (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LA.d10_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k4 : List ℕ := d10_k4_val.val
theorem d10_k4_ok : DivOK3 hm hd_10_k4 4 d10_k4 := by
  have hraw : DivOK3 hm hd_10_k4 4 (mulLayerSlice3 11 10 4 0 4 true (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LA.d10_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_10_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (IntegerMachine.read PrimeAP.Q11LA.d10_k2) (fun _ => rfl) PrimeAP.Q11LA.d10_k2_ok PrimeAP.Q11LA.d10_k2_ok
  unfold d10_k4
  rw [d10_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (5, d5_k4), (10, d10_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 11 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d5_k4_ok
  · exact d10_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 11 1 6 0 1 true (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 11 1 6 0 1 true (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (IntegerMachine.read PrimeAP.Q11LB.d1_k3) (fun _ => rfl) PrimeAP.Q11LB.d1_k3_ok PrimeAP.Q11LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 11 2 6 0 1 true (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 11 2 6 0 1 true (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (IntegerMachine.read PrimeAP.Q11LB.d2_k3) (fun _ => rfl) PrimeAP.Q11LB.d2_k3_ok PrimeAP.Q11LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_5_k6 : (5 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k6_val : {v : List ℕ // v = mulLayerSlice3 11 5 6 0 4 true (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k6 : List ℕ := d5_k6_val.val
theorem d5_k6_ok : DivOK3 hm hd_5_k6 6 d5_k6 := by
  have hraw : DivOK3 hm hd_5_k6 6 (mulLayerSlice3 11 5 6 0 4 true (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LB.d5_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_5_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (IntegerMachine.read PrimeAP.Q11LB.d5_k3) (fun _ => rfl) PrimeAP.Q11LB.d5_k3_ok PrimeAP.Q11LB.d5_k3_ok
  unfold d5_k6
  rw [d5_k6_val.property]
  exact hraw

private theorem hd_10_k6 : (10 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k6_val : {v : List ℕ // v = mulLayerSlice3 11 10 6 0 4 true (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k6 : List ℕ := d10_k6_val.val
theorem d10_k6_ok : DivOK3 hm hd_10_k6 6 d10_k6 := by
  have hraw : DivOK3 hm hd_10_k6 6 (mulLayerSlice3 11 10 6 0 4 true (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LB.d10_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_10_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (IntegerMachine.read PrimeAP.Q11LB.d10_k3) (fun _ => rfl) PrimeAP.Q11LB.d10_k3_ok PrimeAP.Q11LB.d10_k3_ok
  unfold d10_k6
  rw [d10_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (5, d5_k6), (10, d10_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 11 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d5_k6_ok
  · exact d10_k6_ok

end PrimeAP.Q11LC
