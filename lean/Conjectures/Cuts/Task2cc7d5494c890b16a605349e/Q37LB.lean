import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q37LA

namespace PrimeAP.Q37LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 37 := by decide

private theorem divs_cases : ∀ d : Fin 37, d.val ∣ size 37 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 9 ∨ d.val = 12 ∨ d.val = 18 ∨ d.val = 36 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 37 1 0 1 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 37 1 0 1 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d1_k2 PrimeAP.Q37LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 37 2 0 1 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 37 2 0 1 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d2_k2 PrimeAP.Q37LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_3_k3 : (3 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k3_val : {v : List ℕ // v = mulFromChunksL3 37 3 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d3_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k3 : List ℕ := d3_k3_val.val
theorem d3_k3_ok : DivOK3 hm hd_3_k3 3 d3_k3 := by
  have hraw : DivOK3 hm hd_3_k3 3 (mulFromChunksL3 37 3 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d3_k2) :=
    mulFromChunksL3_divOK hm hd_3_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d3_k2 PrimeAP.Q37LA.d3_k2_ok
  unfold d3_k3
  rw [d3_k3_val.property]
  exact hraw

private theorem hd_4_k3 : (4 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k3_val : {v : List ℕ // v = mulFromChunksL3 37 4 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d4_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k3 : List ℕ := d4_k3_val.val
theorem d4_k3_ok : DivOK3 hm hd_4_k3 3 d4_k3 := by
  have hraw : DivOK3 hm hd_4_k3 3 (mulFromChunksL3 37 4 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d4_k2) :=
    mulFromChunksL3_divOK hm hd_4_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d4_k2 PrimeAP.Q37LA.d4_k2_ok
  unfold d4_k3
  rw [d4_k3_val.property]
  exact hraw

private theorem hd_6_k3 : (6 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k3_val : {v : List ℕ // v = mulFromChunksL3 37 6 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d6_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k3 : List ℕ := d6_k3_val.val
theorem d6_k3_ok : DivOK3 hm hd_6_k3 3 d6_k3 := by
  have hraw : DivOK3 hm hd_6_k3 3 (mulFromChunksL3 37 6 0 2 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d6_k2) :=
    mulFromChunksL3_divOK hm hd_6_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d6_k2 PrimeAP.Q37LA.d6_k2_ok
  unfold d6_k3
  rw [d6_k3_val.property]
  exact hraw

private theorem hd_9_k3 : (9 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d9_k3_val : {v : List ℕ // v = mulFromChunksL3 37 9 0 6 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d9_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d9_k3 : List ℕ := d9_k3_val.val
theorem d9_k3_ok : DivOK3 hm hd_9_k3 3 d9_k3 := by
  have hraw : DivOK3 hm hd_9_k3 3 (mulFromChunksL3 37 9 0 6 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d9_k2) :=
    mulFromChunksL3_divOK hm hd_9_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d9_k2 PrimeAP.Q37LA.d9_k2_ok
  unfold d9_k3
  rw [d9_k3_val.property]
  exact hraw

private theorem hd_12_k3 : (12 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d12_k3_val : {v : List ℕ // v = mulFromChunksL3 37 12 0 4 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d12_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d12_k3 : List ℕ := d12_k3_val.val
theorem d12_k3_ok : DivOK3 hm hd_12_k3 3 d12_k3 := by
  have hraw : DivOK3 hm hd_12_k3 3 (mulFromChunksL3 37 12 0 4 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d12_k2) :=
    mulFromChunksL3_divOK hm hd_12_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d12_k2 PrimeAP.Q37LA.d12_k2_ok
  unfold d12_k3
  rw [d12_k3_val.property]
  exact hraw

private theorem hd_18_k3 : (18 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d18_k3_val : {v : List ℕ // v = mulFromChunksL3 37 18 0 6 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d18_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d18_k3 : List ℕ := d18_k3_val.val
theorem d18_k3_ok : DivOK3 hm hd_18_k3 3 d18_k3 := by
  have hraw : DivOK3 hm hd_18_k3 3 (mulFromChunksL3 37 18 0 6 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d18_k2) :=
    mulFromChunksL3_divOK hm hd_18_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d18_k2 PrimeAP.Q37LA.d18_k2_ok
  unfold d18_k3
  rw [d18_k3_val.property]
  exact hraw

private theorem hd_36_k3 : (36 : ℕ) ∣ size 37 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d36_k3_val : {v : List ℕ // v = mulFromChunksL3 37 36 0 12 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d36_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d36_k3 : List ℕ := d36_k3_val.val
theorem d36_k3_ok : DivOK3 hm hd_36_k3 3 d36_k3 := by
  have hraw : DivOK3 hm hd_36_k3 3 (mulFromChunksL3 37 36 0 12 PrimeAP.Q37Part.chunks PrimeAP.Q37LA.d36_k2) :=
    mulFromChunksL3_divOK hm hd_36_k3 PrimeAP.Q37Part.chunks PrimeAP.Q37Part.chunks_ok PrimeAP.Q37Part.chunks_cover PrimeAP.Q37LA.d36_k2 PrimeAP.Q37LA.d36_k2_ok
  unfold d36_k3
  rw [d36_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (3, d3_k3), (4, d4_k3), (6, d6_k3), (9, d9_k3), (12, d12_k3), (18, d18_k3), (36, d36_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 37 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d3_k3_ok
  · exact d4_k3_ok
  · exact d6_k3_ok
  · exact d9_k3_ok
  · exact d12_k3_ok
  · exact d18_k3_ok
  · exact d36_k3_ok

end PrimeAP.Q37LB
