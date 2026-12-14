import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41L1

namespace PrimeAP.Q41LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 41 := by decide

private theorem divs_cases : ∀ d : Fin 41, d.val ∣ size 41 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 ∨ d.val = 5 ∨ d.val = 8 ∨ d.val = 10 ∨ d.val = 20 ∨ d.val = 40 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulLayerSlice3 41 1 2 0 1 true (IntegerMachine.read PrimeAP.Q41L1.d1_k1) (IntegerMachine.read PrimeAP.Q41L1.d1_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulLayerSlice3 41 1 2 0 1 true (IntegerMachine.read PrimeAP.Q41L1.d1_k1) (IntegerMachine.read PrimeAP.Q41L1.d1_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_1_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d1_k1) (IntegerMachine.read PrimeAP.Q41L1.d1_k1) (fun _ => rfl) PrimeAP.Q41L1.d1_k1_ok PrimeAP.Q41L1.d1_k1_ok
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulLayerSlice3 41 2 2 0 1 true (IntegerMachine.read PrimeAP.Q41L1.d2_k1) (IntegerMachine.read PrimeAP.Q41L1.d2_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulLayerSlice3 41 2 2 0 1 true (IntegerMachine.read PrimeAP.Q41L1.d2_k1) (IntegerMachine.read PrimeAP.Q41L1.d2_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_2_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d2_k1) (IntegerMachine.read PrimeAP.Q41L1.d2_k1) (fun _ => rfl) PrimeAP.Q41L1.d2_k1_ok PrimeAP.Q41L1.d2_k1_ok
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_4_k2 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k2_val : {v : List ℕ // v = mulLayerSlice3 41 4 2 0 2 true (IntegerMachine.read PrimeAP.Q41L1.d4_k1) (IntegerMachine.read PrimeAP.Q41L1.d4_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k2 : List ℕ := d4_k2_val.val
theorem d4_k2_ok : DivOK3 hm hd_4_k2 2 d4_k2 := by
  have hraw : DivOK3 hm hd_4_k2 2 (mulLayerSlice3 41 4 2 0 2 true (IntegerMachine.read PrimeAP.Q41L1.d4_k1) (IntegerMachine.read PrimeAP.Q41L1.d4_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_4_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d4_k1) (IntegerMachine.read PrimeAP.Q41L1.d4_k1) (fun _ => rfl) PrimeAP.Q41L1.d4_k1_ok PrimeAP.Q41L1.d4_k1_ok
  unfold d4_k2
  rw [d4_k2_val.property]
  exact hraw

private theorem hd_5_k2 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k2_val : {v : List ℕ // v = mulLayerSlice3 41 5 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d5_k1) (IntegerMachine.read PrimeAP.Q41L1.d5_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k2 : List ℕ := d5_k2_val.val
theorem d5_k2_ok : DivOK3 hm hd_5_k2 2 d5_k2 := by
  have hraw : DivOK3 hm hd_5_k2 2 (mulLayerSlice3 41 5 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d5_k1) (IntegerMachine.read PrimeAP.Q41L1.d5_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_5_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d5_k1) (IntegerMachine.read PrimeAP.Q41L1.d5_k1) (fun _ => rfl) PrimeAP.Q41L1.d5_k1_ok PrimeAP.Q41L1.d5_k1_ok
  unfold d5_k2
  rw [d5_k2_val.property]
  exact hraw

private theorem hd_8_k2 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k2_val : {v : List ℕ // v = mulLayerSlice3 41 8 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d8_k1) (IntegerMachine.read PrimeAP.Q41L1.d8_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k2 : List ℕ := d8_k2_val.val
theorem d8_k2_ok : DivOK3 hm hd_8_k2 2 d8_k2 := by
  have hraw : DivOK3 hm hd_8_k2 2 (mulLayerSlice3 41 8 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d8_k1) (IntegerMachine.read PrimeAP.Q41L1.d8_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_8_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d8_k1) (IntegerMachine.read PrimeAP.Q41L1.d8_k1) (fun _ => rfl) PrimeAP.Q41L1.d8_k1_ok PrimeAP.Q41L1.d8_k1_ok
  unfold d8_k2
  rw [d8_k2_val.property]
  exact hraw

private theorem hd_10_k2 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k2_val : {v : List ℕ // v = mulLayerSlice3 41 10 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d10_k1) (IntegerMachine.read PrimeAP.Q41L1.d10_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k2 : List ℕ := d10_k2_val.val
theorem d10_k2_ok : DivOK3 hm hd_10_k2 2 d10_k2 := by
  have hraw : DivOK3 hm hd_10_k2 2 (mulLayerSlice3 41 10 2 0 4 true (IntegerMachine.read PrimeAP.Q41L1.d10_k1) (IntegerMachine.read PrimeAP.Q41L1.d10_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_10_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d10_k1) (IntegerMachine.read PrimeAP.Q41L1.d10_k1) (fun _ => rfl) PrimeAP.Q41L1.d10_k1_ok PrimeAP.Q41L1.d10_k1_ok
  unfold d10_k2
  rw [d10_k2_val.property]
  exact hraw

private theorem hd_20_k2 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k2_val : {v : List ℕ // v = mulLayerSlice3 41 20 2 0 8 true (IntegerMachine.read PrimeAP.Q41L1.d20_k1) (IntegerMachine.read PrimeAP.Q41L1.d20_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k2 : List ℕ := d20_k2_val.val
theorem d20_k2_ok : DivOK3 hm hd_20_k2 2 d20_k2 := by
  have hraw : DivOK3 hm hd_20_k2 2 (mulLayerSlice3 41 20 2 0 8 true (IntegerMachine.read PrimeAP.Q41L1.d20_k1) (IntegerMachine.read PrimeAP.Q41L1.d20_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_20_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d20_k1) (IntegerMachine.read PrimeAP.Q41L1.d20_k1) (fun _ => rfl) PrimeAP.Q41L1.d20_k1_ok PrimeAP.Q41L1.d20_k1_ok
  unfold d20_k2
  rw [d20_k2_val.property]
  exact hraw

private theorem hd_40_k2 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k2_val : {v : List ℕ // v = mulLayerKarat40 41 2 true (IntegerMachine.read PrimeAP.Q41L1.d40_k1) (IntegerMachine.read PrimeAP.Q41L1.d40_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k2 : List ℕ := d40_k2_val.val
theorem d40_k2_ok : DivOK3 hm hd_40_k2 2 d40_k2 := by
  have hraw : DivOK3 hm hd_40_k2 2 (mulLayerKarat40 41 2 true (IntegerMachine.read PrimeAP.Q41L1.d40_k1) (IntegerMachine.read PrimeAP.Q41L1.d40_k1)) :=
    mulLayerKarat40_divOK (a := 1) (b := 1) hm hd_40_k2 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q41L1.d40_k1) (IntegerMachine.read PrimeAP.Q41L1.d40_k1) (fun _ => rfl) PrimeAP.Q41L1.d40_k1_ok PrimeAP.Q41L1.d40_k1_ok
  unfold d40_k2
  rw [d40_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (4, d4_k2), (5, d5_k2), (8, d8_k2), (10, d10_k2), (20, d20_k2), (40, d40_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 41 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d4_k2_ok
  · exact d5_k2_ok
  · exact d8_k2_ok
  · exact d10_k2_ok
  · exact d20_k2_ok
  · exact d40_k2_ok

end PrimeAP.Q41LA
