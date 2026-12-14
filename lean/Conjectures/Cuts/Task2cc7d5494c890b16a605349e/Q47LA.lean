import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47L1

namespace PrimeAP.Q47LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

private theorem divs_cases : ∀ d : Fin 47, d.val ∣ size 47 → d.val = 1 ∨ d.val = 2 ∨ d.val = 23 ∨ d.val = 46 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulLayerSlice3 47 1 2 0 1 true (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47L1.d1_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulLayerSlice3 47 1 2 0 1 true (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47L1.d1_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_1_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (fun _ => rfl) PrimeAP.Q47L1.d1_k1_ok PrimeAP.Q47L1.d1_k1_ok
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulLayerSlice3 47 2 2 0 1 true (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47L1.d2_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulLayerSlice3 47 2 2 0 1 true (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47L1.d2_k1)) :=
    mulLayer3_divOK (a := 1) (b := 1) hm hd_2_k2 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (fun _ => rfl) PrimeAP.Q47L1.d2_k1_ok PrimeAP.Q47L1.d2_k1_ok
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_23_k2 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k2_val : {v : List ℕ // v = mulLayerKarat23 47 2 true (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47L1.d23_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k2 : List ℕ := d23_k2_val.val
theorem d23_k2_ok : DivOK3 hm hd_23_k2 2 d23_k2 := by
  have hraw : DivOK3 hm hd_23_k2 2 (mulLayerKarat23 47 2 true (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47L1.d23_k1)) :=
    mulLayerKarat23_divOK (a := 1) (b := 1) hm hd_23_k2 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (fun _ => rfl) PrimeAP.Q47L1.d23_k1_ok PrimeAP.Q47L1.d23_k1_ok
  unfold d23_k2
  rw [d23_k2_val.property]
  exact hraw

private theorem hd_46_k2 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k2_val : {v : List ℕ // v = mulLayerKarat23 47 2 true (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47L1.d46_k1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k2 : List ℕ := d46_k2_val.val
theorem d46_k2_ok : DivOK3 hm hd_46_k2 2 d46_k2 := by
  have hraw : DivOK3 hm hd_46_k2 2 (mulLayerKarat23 47 2 true (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47L1.d46_k1)) :=
    mulLayerKarat23_divOK (a := 1) (b := 1) hm hd_46_k2 (by decide) (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (fun _ => rfl) PrimeAP.Q47L1.d46_k1_ok PrimeAP.Q47L1.d46_k1_ok
  unfold d46_k2
  rw [d46_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (23, d23_k2), (46, d46_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d23_k2_ok
  · exact d46_k2_ok

end PrimeAP.Q47LA
