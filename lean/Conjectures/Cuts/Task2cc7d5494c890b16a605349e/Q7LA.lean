import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q7Part

namespace PrimeAP.Q7LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 7 := by decide

private theorem divs_cases : ∀ d : Fin 7, d.val ∣ size 7 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 6 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulFromChunksL2 7 1 0 1 PrimeAP.Q7Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulFromChunksL2 7 1 0 1 PrimeAP.Q7Part.chunks) :=
    mulFromChunksL2_divOK hm hd_1_k2 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulFromChunksL2 7 2 0 1 PrimeAP.Q7Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulFromChunksL2 7 2 0 1 PrimeAP.Q7Part.chunks) :=
    mulFromChunksL2_divOK hm hd_2_k2 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_3_k2 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k2_val : {v : List ℕ // v = mulFromChunksL2 7 3 0 2 PrimeAP.Q7Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k2 : List ℕ := d3_k2_val.val
theorem d3_k2_ok : DivOK3 hm hd_3_k2 2 d3_k2 := by
  have hraw : DivOK3 hm hd_3_k2 2 (mulFromChunksL2 7 3 0 2 PrimeAP.Q7Part.chunks) :=
    mulFromChunksL2_divOK hm hd_3_k2 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover
  unfold d3_k2
  rw [d3_k2_val.property]
  exact hraw

private theorem hd_6_k2 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k2_val : {v : List ℕ // v = mulFromChunksL2 7 6 0 2 PrimeAP.Q7Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k2 : List ℕ := d6_k2_val.val
theorem d6_k2_ok : DivOK3 hm hd_6_k2 2 d6_k2 := by
  have hraw : DivOK3 hm hd_6_k2 2 (mulFromChunksL2 7 6 0 2 PrimeAP.Q7Part.chunks) :=
    mulFromChunksL2_divOK hm hd_6_k2 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover
  unfold d6_k2
  rw [d6_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (3, d3_k2), (6, d6_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d3_k2_ok
  · exact d6_k2_ok

private theorem hd_1_k3 : (1 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 7 1 0 1 PrimeAP.Q7Part.chunks d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 7 1 0 1 PrimeAP.Q7Part.chunks d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover d1_k2 d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 7 2 0 1 PrimeAP.Q7Part.chunks d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 7 2 0 1 PrimeAP.Q7Part.chunks d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover d2_k2 d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_3_k3 : (3 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k3_val : {v : List ℕ // v = mulFromChunksL3 7 3 0 2 PrimeAP.Q7Part.chunks d3_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k3 : List ℕ := d3_k3_val.val
theorem d3_k3_ok : DivOK3 hm hd_3_k3 3 d3_k3 := by
  have hraw : DivOK3 hm hd_3_k3 3 (mulFromChunksL3 7 3 0 2 PrimeAP.Q7Part.chunks d3_k2) :=
    mulFromChunksL3_divOK hm hd_3_k3 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover d3_k2 d3_k2_ok
  unfold d3_k3
  rw [d3_k3_val.property]
  exact hraw

private theorem hd_6_k3 : (6 : ℕ) ∣ size 7 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k3_val : {v : List ℕ // v = mulFromChunksL3 7 6 0 2 PrimeAP.Q7Part.chunks d6_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k3 : List ℕ := d6_k3_val.val
theorem d6_k3_ok : DivOK3 hm hd_6_k3 3 d6_k3 := by
  have hraw : DivOK3 hm hd_6_k3 3 (mulFromChunksL3 7 6 0 2 PrimeAP.Q7Part.chunks d6_k2) :=
    mulFromChunksL3_divOK hm hd_6_k3 PrimeAP.Q7Part.chunks PrimeAP.Q7Part.chunks_ok PrimeAP.Q7Part.chunks_cover d6_k2 d6_k2_ok
  unfold d6_k3
  rw [d6_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (3, d3_k3), (6, d6_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 7 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d3_k3_ok
  · exact d6_k3_ok

end PrimeAP.Q7LA
