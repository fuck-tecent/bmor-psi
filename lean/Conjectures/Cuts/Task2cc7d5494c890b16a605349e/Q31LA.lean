import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31Part

namespace PrimeAP.Q31LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 31 := by decide

private theorem divs_cases : ∀ d : Fin 31, d.val ∣ size 31 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 10 ∨ d.val = 15 ∨ d.val = 30 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulFromChunksL2 31 1 0 1 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulFromChunksL2 31 1 0 1 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_1_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulFromChunksL2 31 2 0 1 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulFromChunksL2 31 2 0 1 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_2_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_3_k2 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k2_val : {v : List ℕ // v = mulFromChunksL2 31 3 0 2 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k2 : List ℕ := d3_k2_val.val
theorem d3_k2_ok : DivOK3 hm hd_3_k2 2 d3_k2 := by
  have hraw : DivOK3 hm hd_3_k2 2 (mulFromChunksL2 31 3 0 2 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_3_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d3_k2
  rw [d3_k2_val.property]
  exact hraw

private theorem hd_5_k2 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k2_val : {v : List ℕ // v = mulFromChunksL2 31 5 0 4 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k2 : List ℕ := d5_k2_val.val
theorem d5_k2_ok : DivOK3 hm hd_5_k2 2 d5_k2 := by
  have hraw : DivOK3 hm hd_5_k2 2 (mulFromChunksL2 31 5 0 4 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_5_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d5_k2
  rw [d5_k2_val.property]
  exact hraw

private theorem hd_6_k2 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k2_val : {v : List ℕ // v = mulFromChunksL2 31 6 0 2 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k2 : List ℕ := d6_k2_val.val
theorem d6_k2_ok : DivOK3 hm hd_6_k2 2 d6_k2 := by
  have hraw : DivOK3 hm hd_6_k2 2 (mulFromChunksL2 31 6 0 2 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_6_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d6_k2
  rw [d6_k2_val.property]
  exact hraw

private theorem hd_10_k2 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k2_val : {v : List ℕ // v = mulFromChunksL2 31 10 0 4 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k2 : List ℕ := d10_k2_val.val
theorem d10_k2_ok : DivOK3 hm hd_10_k2 2 d10_k2 := by
  have hraw : DivOK3 hm hd_10_k2 2 (mulFromChunksL2 31 10 0 4 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_10_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d10_k2
  rw [d10_k2_val.property]
  exact hraw

private theorem hd_15_k2 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k2_val : {v : List ℕ // v = mulFromChunksL2 31 15 0 8 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k2 : List ℕ := d15_k2_val.val
theorem d15_k2_ok : DivOK3 hm hd_15_k2 2 d15_k2 := by
  have hraw : DivOK3 hm hd_15_k2 2 (mulFromChunksL2 31 15 0 8 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_15_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d15_k2
  rw [d15_k2_val.property]
  exact hraw

private theorem hd_30_k2 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k2_val : {v : List ℕ // v = mulFromChunksL2 31 30 0 8 PrimeAP.Q31Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k2 : List ℕ := d30_k2_val.val
theorem d30_k2_ok : DivOK3 hm hd_30_k2 2 d30_k2 := by
  have hraw : DivOK3 hm hd_30_k2 2 (mulFromChunksL2 31 30 0 8 PrimeAP.Q31Part.chunks) :=
    mulFromChunksL2_divOK hm hd_30_k2 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover
  unfold d30_k2
  rw [d30_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (3, d3_k2), (5, d5_k2), (6, d6_k2), (10, d10_k2), (15, d15_k2), (30, d30_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d3_k2_ok
  · exact d5_k2_ok
  · exact d6_k2_ok
  · exact d10_k2_ok
  · exact d15_k2_ok
  · exact d30_k2_ok

end PrimeAP.Q31LA
