import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47L1
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47LA

namespace PrimeAP.Q47LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

private theorem divs_cases : ∀ d : Fin 47, d.val ∣ size 47 → d.val = 1 ∨ d.val = 2 ∨ d.val = 23 ∨ d.val = 46 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulLayerSlice3 47 1 3 0 1 false (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulLayerSlice3 47 1 3 0 1 false (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47LA.d1_k2)) :=
    mulLayer3_divOK (a := 1) (b := 2) hm hd_1_k3 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47L1.d1_k1) (IntegerMachine.read PrimeAP.Q47LA.d1_k2) (by simp) PrimeAP.Q47L1.d1_k1_ok PrimeAP.Q47LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulLayerSlice3 47 2 3 0 1 false (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulLayerSlice3 47 2 3 0 1 false (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47LA.d2_k2)) :=
    mulLayer3_divOK (a := 1) (b := 2) hm hd_2_k3 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47L1.d2_k1) (IntegerMachine.read PrimeAP.Q47LA.d2_k2) (by simp) PrimeAP.Q47L1.d2_k1_ok PrimeAP.Q47LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_23_k3 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k3_val : {v : List ℕ // v = mulLayerKarat23 47 3 false (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47LA.d23_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k3 : List ℕ := d23_k3_val.val
theorem d23_k3_ok : DivOK3 hm hd_23_k3 3 d23_k3 := by
  have hraw : DivOK3 hm hd_23_k3 3 (mulLayerKarat23 47 3 false (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47LA.d23_k2)) :=
    mulLayerKarat23_divOK (a := 1) (b := 2) hm hd_23_k3 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47L1.d23_k1) (IntegerMachine.read PrimeAP.Q47LA.d23_k2) (by simp) PrimeAP.Q47L1.d23_k1_ok PrimeAP.Q47LA.d23_k2_ok
  unfold d23_k3
  rw [d23_k3_val.property]
  exact hraw

private theorem hd_46_k3 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k3_val : {v : List ℕ // v = mulLayerKarat23 47 3 false (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47LA.d46_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k3 : List ℕ := d46_k3_val.val
theorem d46_k3_ok : DivOK3 hm hd_46_k3 3 d46_k3 := by
  have hraw : DivOK3 hm hd_46_k3 3 (mulLayerKarat23 47 3 false (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47LA.d46_k2)) :=
    mulLayerKarat23_divOK (a := 1) (b := 2) hm hd_46_k3 (by decide) (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q47L1.d46_k1) (IntegerMachine.read PrimeAP.Q47LA.d46_k2) (by simp) PrimeAP.Q47L1.d46_k1_ok PrimeAP.Q47LA.d46_k2_ok
  unfold d46_k3
  rw [d46_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (23, d23_k3), (46, d46_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 47 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d23_k3_ok
  · exact d46_k3_ok

end PrimeAP.Q47LB
