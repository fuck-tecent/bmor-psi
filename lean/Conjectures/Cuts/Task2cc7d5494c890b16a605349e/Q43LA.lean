import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43Part

namespace PrimeAP.Q43LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 43 := by decide

private theorem divs_cases : ∀ d : Fin 43, d.val ∣ size 43 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 21 ∨ d.val = 42 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulFromChunksL2 43 1 0 1 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulFromChunksL2 43 1 0 1 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_1_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulFromChunksL2 43 2 0 1 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulFromChunksL2 43 2 0 1 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_2_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_3_k2 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k2_val : {v : List ℕ // v = mulFromChunksL2 43 3 0 2 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k2 : List ℕ := d3_k2_val.val
theorem d3_k2_ok : DivOK3 hm hd_3_k2 2 d3_k2 := by
  have hraw : DivOK3 hm hd_3_k2 2 (mulFromChunksL2 43 3 0 2 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_3_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d3_k2
  rw [d3_k2_val.property]
  exact hraw

private theorem hd_6_k2 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k2_val : {v : List ℕ // v = mulFromChunksL2 43 6 0 2 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k2 : List ℕ := d6_k2_val.val
theorem d6_k2_ok : DivOK3 hm hd_6_k2 2 d6_k2 := by
  have hraw : DivOK3 hm hd_6_k2 2 (mulFromChunksL2 43 6 0 2 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_6_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d6_k2
  rw [d6_k2_val.property]
  exact hraw

private theorem hd_7_k2 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k2_val : {v : List ℕ // v = mulFromChunksL2 43 7 0 6 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k2 : List ℕ := d7_k2_val.val
theorem d7_k2_ok : DivOK3 hm hd_7_k2 2 d7_k2 := by
  have hraw : DivOK3 hm hd_7_k2 2 (mulFromChunksL2 43 7 0 6 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_7_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d7_k2
  rw [d7_k2_val.property]
  exact hraw

private theorem hd_14_k2 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k2_val : {v : List ℕ // v = mulFromChunksL2 43 14 0 6 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k2 : List ℕ := d14_k2_val.val
theorem d14_k2_ok : DivOK3 hm hd_14_k2 2 d14_k2 := by
  have hraw : DivOK3 hm hd_14_k2 2 (mulFromChunksL2 43 14 0 6 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_14_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d14_k2
  rw [d14_k2_val.property]
  exact hraw

private theorem hd_21_k2 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k2_val : {v : List ℕ // v = mulFromChunksL2 43 21 0 12 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k2 : List ℕ := d21_k2_val.val
theorem d21_k2_ok : DivOK3 hm hd_21_k2 2 d21_k2 := by
  have hraw : DivOK3 hm hd_21_k2 2 (mulFromChunksL2 43 21 0 12 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_21_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d21_k2
  rw [d21_k2_val.property]
  exact hraw

private theorem hd_42_k2 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k2_val : {v : List ℕ // v = mulFromChunksL2 43 42 0 12 PrimeAP.Q43Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k2 : List ℕ := d42_k2_val.val
theorem d42_k2_ok : DivOK3 hm hd_42_k2 2 d42_k2 := by
  have hraw : DivOK3 hm hd_42_k2 2 (mulFromChunksL2 43 42 0 12 PrimeAP.Q43Part.chunks) :=
    mulFromChunksL2_divOK hm hd_42_k2 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover
  unfold d42_k2
  rw [d42_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (3, d3_k2), (6, d6_k2), (7, d7_k2), (14, d14_k2), (21, d21_k2), (42, d42_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d3_k2_ok
  · exact d6_k2_ok
  · exact d7_k2_ok
  · exact d14_k2_ok
  · exact d21_k2_ok
  · exact d42_k2_ok

end PrimeAP.Q43LA
