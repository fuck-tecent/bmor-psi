import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Part

namespace PrimeAP.Q29LA
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 29 := by decide

private theorem divs_cases : ∀ d : Fin 29, d.val ∣ size 29 → d.val = 1 ∨ d.val = 2 ∨ d.val = 4 ∨ d.val = 7 ∨ d.val = 14 ∨ d.val = 28 := by
  decide +kernel

private theorem hd_1_k2 : (1 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k2_val : {v : List ℕ // v = mulFromChunksL2 29 1 0 1 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k2 : List ℕ := d1_k2_val.val
theorem d1_k2_ok : DivOK3 hm hd_1_k2 2 d1_k2 := by
  have hraw : DivOK3 hm hd_1_k2 2 (mulFromChunksL2 29 1 0 1 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_1_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d1_k2
  rw [d1_k2_val.property]
  exact hraw

private theorem hd_2_k2 : (2 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k2_val : {v : List ℕ // v = mulFromChunksL2 29 2 0 1 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k2 : List ℕ := d2_k2_val.val
theorem d2_k2_ok : DivOK3 hm hd_2_k2 2 d2_k2 := by
  have hraw : DivOK3 hm hd_2_k2 2 (mulFromChunksL2 29 2 0 1 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_2_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d2_k2
  rw [d2_k2_val.property]
  exact hraw

private theorem hd_4_k2 : (4 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k2_val : {v : List ℕ // v = mulFromChunksL2 29 4 0 2 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k2 : List ℕ := d4_k2_val.val
theorem d4_k2_ok : DivOK3 hm hd_4_k2 2 d4_k2 := by
  have hraw : DivOK3 hm hd_4_k2 2 (mulFromChunksL2 29 4 0 2 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_4_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d4_k2
  rw [d4_k2_val.property]
  exact hraw

private theorem hd_7_k2 : (7 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d7_k2_val : {v : List ℕ // v = mulFromChunksL2 29 7 0 6 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d7_k2 : List ℕ := d7_k2_val.val
theorem d7_k2_ok : DivOK3 hm hd_7_k2 2 d7_k2 := by
  have hraw : DivOK3 hm hd_7_k2 2 (mulFromChunksL2 29 7 0 6 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_7_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d7_k2
  rw [d7_k2_val.property]
  exact hraw

private theorem hd_14_k2 : (14 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d14_k2_val : {v : List ℕ // v = mulFromChunksL2 29 14 0 6 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d14_k2 : List ℕ := d14_k2_val.val
theorem d14_k2_ok : DivOK3 hm hd_14_k2 2 d14_k2 := by
  have hraw : DivOK3 hm hd_14_k2 2 (mulFromChunksL2 29 14 0 6 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_14_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d14_k2
  rw [d14_k2_val.property]
  exact hraw

private theorem hd_28_k2 : (28 : ℕ) ∣ size 29 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d28_k2_val : {v : List ℕ // v = mulFromChunksL2 29 28 0 12 PrimeAP.Q29Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d28_k2 : List ℕ := d28_k2_val.val
theorem d28_k2_ok : DivOK3 hm hd_28_k2 2 d28_k2 := by
  have hraw : DivOK3 hm hd_28_k2 2 (mulFromChunksL2 29 28 0 12 PrimeAP.Q29Part.chunks) :=
    mulFromChunksL2_divOK hm hd_28_k2 PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29Part.chunks_cover
  unfold d28_k2
  rw [d28_k2_val.property]
  exact hraw

noncomputable def L2 : List (ℕ × List ℕ) := [(1, d1_k2), (2, d2_k2), (4, d4_k2), (7, d7_k2), (14, d14_k2), (28, d28_k2)]

theorem L2_valid : ValidLayer3 hm 2 (evalLayer L2) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 29 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k2_ok
  · exact d2_k2_ok
  · exact d4_k2_ok
  · exact d7_k2_ok
  · exact d14_k2_ok
  · exact d28_k2_ok

end PrimeAP.Q29LA
