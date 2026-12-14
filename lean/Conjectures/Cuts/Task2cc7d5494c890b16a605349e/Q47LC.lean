import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LB

namespace PrimeAP.Q47LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

private theorem divs_cases : ∀ d : Fin 47, d.val ∣ size 47 → d.val = 1 ∨ d.val = 2 ∨ d.val = 23 ∨ d.val = 46 := by
  decide +kernel

private theorem hd_1_k4 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 47 1 4 0 1 true (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 47 1 4 0 1 true (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (fun _ => rfl) PrimeAP.Q47LA.d1_k2_ok PrimeAP.Q47LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 47 2 4 0 1 true (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 47 2 4 0 1 true (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (fun _ => rfl) PrimeAP.Q47LA.d2_k2_ok PrimeAP.Q47LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_23_k4 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k4_val : {v : List ℕ // v = mulLayerKarat23 47 4 true (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LA.d23_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k4 : List ℕ := d23_k4_val.val
theorem d23_k4_ok : DivOK3 hm hd_23_k4 4 d23_k4 := by
  have hraw : DivOK3 hm hd_23_k4 4 (mulLayerKarat23 47 4 true (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LA.d23_k2)) :=
    mulLayerKarat23_divOK (a := 2) (b := 2) hm hd_23_k4 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (fun _ => rfl) PrimeAP.Q47LA.d23_k2_ok PrimeAP.Q47LA.d23_k2_ok
  unfold d23_k4
  rw [d23_k4_val.property]
  exact hraw

private theorem hd_46_k4 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k4_val : {v : List ℕ // v = mulLayerKarat23 47 4 true (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LA.d46_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k4 : List ℕ := d46_k4_val.val
theorem d46_k4_ok : DivOK3 hm hd_46_k4 4 d46_k4 := by
  have hraw : DivOK3 hm hd_46_k4 4 (mulLayerKarat23 47 4 true (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LA.d46_k2)) :=
    mulLayerKarat23_divOK (a := 2) (b := 2) hm hd_46_k4 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (fun _ => rfl) PrimeAP.Q47LA.d46_k2_ok PrimeAP.Q47LA.d46_k2_ok
  unfold d46_k4
  rw [d46_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (23, d23_k4), (46, d46_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d23_k4_ok
  · exact d46_k4_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 47 1 6 0 1 true (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 47 1 6 0 1 true (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (IntegerMachine.read PrimeAP.Q47LB.d1_k3) (fun _ => rfl) PrimeAP.Q47LB.d1_k3_ok PrimeAP.Q47LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 47 2 6 0 1 true (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 47 2 6 0 1 true (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (IntegerMachine.read PrimeAP.Q47LB.d2_k3) (fun _ => rfl) PrimeAP.Q47LB.d2_k3_ok PrimeAP.Q47LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_23_k6 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k6_val : {v : List ℕ // v = mulLayerKarat23 47 6 true (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LB.d23_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k6 : List ℕ := d23_k6_val.val
theorem d23_k6_ok : DivOK3 hm hd_23_k6 6 d23_k6 := by
  have hraw : DivOK3 hm hd_23_k6 6 (mulLayerKarat23 47 6 true (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LB.d23_k3)) :=
    mulLayerKarat23_divOK (a := 3) (b := 3) hm hd_23_k6 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (IntegerMachine.read PrimeAP.Q47LB.d23_k3) (fun _ => rfl) PrimeAP.Q47LB.d23_k3_ok PrimeAP.Q47LB.d23_k3_ok
  unfold d23_k6
  rw [d23_k6_val.property]
  exact hraw

private theorem hd_46_k6 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k6_val : {v : List ℕ // v = mulLayerKarat23 47 6 true (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LB.d46_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k6 : List ℕ := d46_k6_val.val
theorem d46_k6_ok : DivOK3 hm hd_46_k6 6 d46_k6 := by
  have hraw : DivOK3 hm hd_46_k6 6 (mulLayerKarat23 47 6 true (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LB.d46_k3)) :=
    mulLayerKarat23_divOK (a := 3) (b := 3) hm hd_46_k6 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (IntegerMachine.read PrimeAP.Q47LB.d46_k3) (fun _ => rfl) PrimeAP.Q47LB.d46_k3_ok PrimeAP.Q47LB.d46_k3_ok
  unfold d46_k6
  rw [d46_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (23, d23_k6), (46, d46_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d23_k6_ok
  · exact d46_k6_ok

end PrimeAP.Q47LC
