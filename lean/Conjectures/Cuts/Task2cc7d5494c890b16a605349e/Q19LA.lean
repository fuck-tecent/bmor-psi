import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19Part

namespace PrimeAP.Q19LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 19 := by decide

private theorem divs_cases : ∀ d : Fin 19, d.val ∣ size 19 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 9 ∨ d.val = 18 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulFromChunksL2 19 1 0 1 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulFromChunksL2 19 1 0 1 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_1_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulFromChunksL2 19 2 0 1 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulFromChunksL2 19 2 0 1 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_2_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_3_k2 : (3 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k2_val : {v : List ℕ // v = mulFromChunksL2 19 3 0 2 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k2 : List ℕ := d3_k2_val.val
theorem d3_k2_ok : DivOK3 hm hd_3_k2 2 d3_k2 := by
  have hraw : DivOK3 hm hd_3_k2 2 (mulFromChunksL2 19 3 0 2 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_3_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d3_k2
  rw [d3_k2_val.property]
  exact hraw

private theorem hd_6_k2 : (6 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k2_val : {v : List ℕ // v = mulFromChunksL2 19 6 0 2 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k2 : List ℕ := d6_k2_val.val
theorem d6_k2_ok : DivOK3 hm hd_6_k2 2 d6_k2 := by
  have hraw : DivOK3 hm hd_6_k2 2 (mulFromChunksL2 19 6 0 2 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_6_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d6_k2
  rw [d6_k2_val.property]
  exact hraw

private theorem hd_9_k2 : (9 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k2_val : {v : List ℕ // v = mulFromChunksL2 19 9 0 6 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k2 : List ℕ := d9_k2_val.val
theorem d9_k2_ok : DivOK3 hm hd_9_k2 2 d9_k2 := by
  have hraw : DivOK3 hm hd_9_k2 2 (mulFromChunksL2 19 9 0 6 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_9_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d9_k2
  rw [d9_k2_val.property]
  exact hraw

private theorem hd_18_k2 : (18 : ℕ) ∣ size 19 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k2_val : {v : List ℕ // v = mulFromChunksL2 19 18 0 6 PrimeAP.Q19Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k2 : List ℕ := d18_k2_val.val
theorem d18_k2_ok : DivOK3 hm hd_18_k2 2 d18_k2 := by
  have hraw : DivOK3 hm hd_18_k2 2 (mulFromChunksL2 19 18 0 6 PrimeAP.Q19Part.chunks) :=
    mulFromChunksL2_divOK hm hd_18_k2 PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19Part.chunks_cover
  unfold d18_k2
  rw [d18_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (3, d3_k2), (6, d6_k2), (9, d9_k2), (18, d18_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 19 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d3_k2_ok
  · exact d6_k2_ok
  · exact d9_k2_ok
  · exact d18_k2_ok

end PrimeAP.Q19LA
