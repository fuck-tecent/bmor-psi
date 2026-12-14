import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LA

namespace PrimeAP.Q11LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 11 := by decide

private theorem divs_cases : ∀ d : Fin 11, d.val ∣ size 11 → d.val = 1 ∨ d.val = 2 ∨ d.val = 5 ∨ d.val = 10 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 11 1 0 1 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 11 1 0 1 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11Part.chunks_cover PrimeAP.Q11LA.d1_k2 PrimeAP.Q11LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 11 2 0 1 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 11 2 0 1 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11Part.chunks_cover PrimeAP.Q11LA.d2_k2 PrimeAP.Q11LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_5_k3 : (5 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k3_val : {v : List ℕ // v = mulFromChunksL3 11 5 0 4 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d5_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k3 : List ℕ := d5_k3_val.val
theorem d5_k3_ok : DivOK3 hm hd_5_k3 3 d5_k3 := by
  have hraw : DivOK3 hm hd_5_k3 3 (mulFromChunksL3 11 5 0 4 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d5_k2) :=
    mulFromChunksL3_divOK hm hd_5_k3 PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11Part.chunks_cover PrimeAP.Q11LA.d5_k2 PrimeAP.Q11LA.d5_k2_ok
  unfold d5_k3
  rw [d5_k3_val.property]
  exact hraw

private theorem hd_10_k3 : (10 : ℕ) ∣ size 11 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k3_val : {v : List ℕ // v = mulFromChunksL3 11 10 0 4 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d10_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k3 : List ℕ := d10_k3_val.val
theorem d10_k3_ok : DivOK3 hm hd_10_k3 3 d10_k3 := by
  have hraw : DivOK3 hm hd_10_k3 3 (mulFromChunksL3 11 10 0 4 PrimeAP.Q11Part.chunks PrimeAP.Q11LA.d10_k2) :=
    mulFromChunksL3_divOK hm hd_10_k3 PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11Part.chunks_cover PrimeAP.Q11LA.d10_k2 PrimeAP.Q11LA.d10_k2_ok
  unfold d10_k3
  rw [d10_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (5, d5_k3), (10, d10_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 11 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d5_k3_ok
  · exact d10_k3_ok

end PrimeAP.Q11LB
