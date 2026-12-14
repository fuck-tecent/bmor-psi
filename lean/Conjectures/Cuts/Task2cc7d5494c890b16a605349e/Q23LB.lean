import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LA

namespace PrimeAP.Q23LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 23 := by decide

private theorem divs_cases : ∀ d : Fin 23, d.val ∣ size 23 → d.val = 1 ∨ d.val = 2 ∨ d.val = 11 ∨ d.val = 22 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 23 1 0 1 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 23 1 0 1 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23Part.chunks_cover PrimeAP.Q23LA.d1_k2 PrimeAP.Q23LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 23 2 0 1 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 23 2 0 1 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23Part.chunks_cover PrimeAP.Q23LA.d2_k2 PrimeAP.Q23LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_11_k3 : (11 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d11_k3_val : {v : List ℕ // v = mulFromChunksL3 23 11 0 10 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d11_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d11_k3 : List ℕ := d11_k3_val.val
theorem d11_k3_ok : DivOK3 hm hd_11_k3 3 d11_k3 := by
  have hraw : DivOK3 hm hd_11_k3 3 (mulFromChunksL3 23 11 0 10 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d11_k2) :=
    mulFromChunksL3_divOK hm hd_11_k3 PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23Part.chunks_cover PrimeAP.Q23LA.d11_k2 PrimeAP.Q23LA.d11_k2_ok
  unfold d11_k3
  rw [d11_k3_val.property]
  exact hraw

private theorem hd_22_k3 : (22 : ℕ) ∣ size 23 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d22_k3_val : {v : List ℕ // v = mulFromChunksL3 23 22 0 10 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d22_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d22_k3 : List ℕ := d22_k3_val.val
theorem d22_k3_ok : DivOK3 hm hd_22_k3 3 d22_k3 := by
  have hraw : DivOK3 hm hd_22_k3 3 (mulFromChunksL3 23 22 0 10 PrimeAP.Q23Part.chunks PrimeAP.Q23LA.d22_k2) :=
    mulFromChunksL3_divOK hm hd_22_k3 PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23Part.chunks_cover PrimeAP.Q23LA.d22_k2 PrimeAP.Q23LA.d22_k2_ok
  unfold d22_k3
  rw [d22_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (11, d11_k3), (22, d22_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 23 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d11_k3_ok
  · exact d22_k3_ok

end PrimeAP.Q23LB
