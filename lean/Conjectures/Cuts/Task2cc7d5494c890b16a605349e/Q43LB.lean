import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LA

namespace PrimeAP.Q43LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 43 := by decide

private theorem divs_cases : ∀ d : Fin 43, d.val ∣ size 43 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 21 ∨ d.val = 42 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 43 1 0 1 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 43 1 0 1 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d1_k2 PrimeAP.Q43LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 43 2 0 1 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 43 2 0 1 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d2_k2 PrimeAP.Q43LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_3_k3 : (3 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k3_val : {v : List ℕ // v = mulFromChunksL3 43 3 0 2 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d3_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k3 : List ℕ := d3_k3_val.val
theorem d3_k3_ok : DivOK3 hm hd_3_k3 3 d3_k3 := by
  have hraw : DivOK3 hm hd_3_k3 3 (mulFromChunksL3 43 3 0 2 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d3_k2) :=
    mulFromChunksL3_divOK hm hd_3_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d3_k2 PrimeAP.Q43LA.d3_k2_ok
  unfold d3_k3
  rw [d3_k3_val.property]
  exact hraw

private theorem hd_6_k3 : (6 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k3_val : {v : List ℕ // v = mulFromChunksL3 43 6 0 2 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d6_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k3 : List ℕ := d6_k3_val.val
theorem d6_k3_ok : DivOK3 hm hd_6_k3 3 d6_k3 := by
  have hraw : DivOK3 hm hd_6_k3 3 (mulFromChunksL3 43 6 0 2 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d6_k2) :=
    mulFromChunksL3_divOK hm hd_6_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d6_k2 PrimeAP.Q43LA.d6_k2_ok
  unfold d6_k3
  rw [d6_k3_val.property]
  exact hraw

private theorem hd_7_k3 : (7 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k3_val : {v : List ℕ // v = mulFromChunksL3 43 7 0 6 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d7_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k3 : List ℕ := d7_k3_val.val
theorem d7_k3_ok : DivOK3 hm hd_7_k3 3 d7_k3 := by
  have hraw : DivOK3 hm hd_7_k3 3 (mulFromChunksL3 43 7 0 6 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d7_k2) :=
    mulFromChunksL3_divOK hm hd_7_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d7_k2 PrimeAP.Q43LA.d7_k2_ok
  unfold d7_k3
  rw [d7_k3_val.property]
  exact hraw

private theorem hd_14_k3 : (14 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k3_val : {v : List ℕ // v = mulFromChunksL3 43 14 0 6 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d14_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k3 : List ℕ := d14_k3_val.val
theorem d14_k3_ok : DivOK3 hm hd_14_k3 3 d14_k3 := by
  have hraw : DivOK3 hm hd_14_k3 3 (mulFromChunksL3 43 14 0 6 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d14_k2) :=
    mulFromChunksL3_divOK hm hd_14_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d14_k2 PrimeAP.Q43LA.d14_k2_ok
  unfold d14_k3
  rw [d14_k3_val.property]
  exact hraw

private theorem hd_21_k3 : (21 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d21_k3_val : {v : List ℕ // v = mulFromChunksL3 43 21 0 12 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d21_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d21_k3 : List ℕ := d21_k3_val.val
theorem d21_k3_ok : DivOK3 hm hd_21_k3 3 d21_k3 := by
  have hraw : DivOK3 hm hd_21_k3 3 (mulFromChunksL3 43 21 0 12 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d21_k2) :=
    mulFromChunksL3_divOK hm hd_21_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d21_k2 PrimeAP.Q43LA.d21_k2_ok
  unfold d21_k3
  rw [d21_k3_val.property]
  exact hraw

private theorem hd_42_k3 : (42 : ℕ) ∣ size 43 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d42_k3_val : {v : List ℕ // v = mulFromChunksL3 43 42 0 12 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d42_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d42_k3 : List ℕ := d42_k3_val.val
theorem d42_k3_ok : DivOK3 hm hd_42_k3 3 d42_k3 := by
  have hraw : DivOK3 hm hd_42_k3 3 (mulFromChunksL3 43 42 0 12 PrimeAP.Q43Part.chunks PrimeAP.Q43LA.d42_k2) :=
    mulFromChunksL3_divOK hm hd_42_k3 PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43Part.chunks_cover PrimeAP.Q43LA.d42_k2 PrimeAP.Q43LA.d42_k2_ok
  unfold d42_k3
  rw [d42_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (3, d3_k3), (6, d6_k3), (7, d7_k3), (14, d14_k3), (21, d21_k3), (42, d42_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 43 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d3_k3_ok
  · exact d6_k3_ok
  · exact d7_k3_ok
  · exact d14_k3_ok
  · exact d21_k3_ok
  · exact d42_k3_ok

end PrimeAP.Q43LB
