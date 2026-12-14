import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q47Part

namespace PrimeAP.Q47L1
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

private theorem hd_1_k1 : (1 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k1_val : {v : List ℕ // v = initFromChunks 47 1 PrimeAP.Q47Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k1 : List ℕ := d1_k1_val.val
theorem d1_k1_ok : DivOK3 hm hd_1_k1 1 d1_k1 := by
  have hraw : DivOK3 hm hd_1_k1 1 (initFromChunks 47 1 PrimeAP.Q47Part.chunks) :=
    initFromChunks_divOK hm hd_1_k1 PrimeAP.Q47Part.chunks PrimeAP.Q47Part.chunks_ok PrimeAP.Q47Part.chunks_cover
  unfold d1_k1
  rw [d1_k1_val.property]
  exact hraw

private theorem hd_2_k1 : (2 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k1_val : {v : List ℕ // v = initFromChunks 47 2 PrimeAP.Q47Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k1 : List ℕ := d2_k1_val.val
theorem d2_k1_ok : DivOK3 hm hd_2_k1 1 d2_k1 := by
  have hraw : DivOK3 hm hd_2_k1 1 (initFromChunks 47 2 PrimeAP.Q47Part.chunks) :=
    initFromChunks_divOK hm hd_2_k1 PrimeAP.Q47Part.chunks PrimeAP.Q47Part.chunks_ok PrimeAP.Q47Part.chunks_cover
  unfold d2_k1
  rw [d2_k1_val.property]
  exact hraw

private theorem hd_23_k1 : (23 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d23_k1_val : {v : List ℕ // v = initFromChunks 47 23 PrimeAP.Q47Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d23_k1 : List ℕ := d23_k1_val.val
theorem d23_k1_ok : DivOK3 hm hd_23_k1 1 d23_k1 := by
  have hraw : DivOK3 hm hd_23_k1 1 (initFromChunks 47 23 PrimeAP.Q47Part.chunks) :=
    initFromChunks_divOK hm hd_23_k1 PrimeAP.Q47Part.chunks PrimeAP.Q47Part.chunks_ok PrimeAP.Q47Part.chunks_cover
  unfold d23_k1
  rw [d23_k1_val.property]
  exact hraw

private theorem hd_46_k1 : (46 : ℕ) ∣ size 47 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d46_k1_val : {v : List ℕ // v = initFromChunks 47 46 PrimeAP.Q47Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d46_k1 : List ℕ := d46_k1_val.val
theorem d46_k1_ok : DivOK3 hm hd_46_k1 1 d46_k1 := by
  have hraw : DivOK3 hm hd_46_k1 1 (initFromChunks 47 46 PrimeAP.Q47Part.chunks) :=
    initFromChunks_divOK hm hd_46_k1 PrimeAP.Q47Part.chunks PrimeAP.Q47Part.chunks_ok PrimeAP.Q47Part.chunks_cover
  unfold d46_k1
  rw [d46_k1_val.property]
  exact hraw

end PrimeAP.Q47L1
