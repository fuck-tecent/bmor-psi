import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LA

namespace PrimeAP.Q5LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 5 := by decide

private theorem divs_cases : ∀ d : Fin 5, d.val ∣ size 5 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 5 1 0 1 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 5 1 0 1 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5Part.chunks_cover PrimeAP.Q5LA.d1_k2 PrimeAP.Q5LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 5 2 0 1 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 5 2 0 1 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5Part.chunks_cover PrimeAP.Q5LA.d2_k2 PrimeAP.Q5LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_4_k3 : (4 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k3_val : {v : List ℕ // v = mulFromChunksL3 5 4 0 2 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d4_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k3 : List ℕ := d4_k3_val.val
theorem d4_k3_ok : DivOK3 hm hd_4_k3 3 d4_k3 := by
  have hraw : DivOK3 hm hd_4_k3 3 (mulFromChunksL3 5 4 0 2 PrimeAP.Q5Part.chunks PrimeAP.Q5LA.d4_k2) :=
    mulFromChunksL3_divOK hm hd_4_k3 PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5Part.chunks_cover PrimeAP.Q5LA.d4_k2 PrimeAP.Q5LA.d4_k2_ok
  unfold d4_k3
  rw [d4_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (4, d4_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 5 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d4_k3_ok

private theorem hd_1_k4 : (1 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 5 1 4 0 1 true (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 5 1 4 0 1 true (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (IntegerMachine.read PrimeAP.Q5LA.d1_k2) (fun _ => rfl) PrimeAP.Q5LA.d1_k2_ok PrimeAP.Q5LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 5 2 4 0 1 true (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 5 2 4 0 1 true (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (IntegerMachine.read PrimeAP.Q5LA.d2_k2) (fun _ => rfl) PrimeAP.Q5LA.d2_k2_ok PrimeAP.Q5LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_4_k4 : (4 : ℕ) ∣ size 5 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k4_val : {v : List ℕ // v = mulLayerSlice3 5 4 4 0 2 true (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LA.d4_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k4 : List ℕ := d4_k4_val.val
theorem d4_k4_ok : DivOK3 hm hd_4_k4 4 d4_k4 := by
  have hraw : DivOK3 hm hd_4_k4 4 (mulLayerSlice3 5 4 4 0 2 true (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LA.d4_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_4_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (IntegerMachine.read PrimeAP.Q5LA.d4_k2) (fun _ => rfl) PrimeAP.Q5LA.d4_k2_ok PrimeAP.Q5LA.d4_k2_ok
  unfold d4_k4
  rw [d4_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (4, d4_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 5 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d4_k4_ok

end PrimeAP.Q5LB
