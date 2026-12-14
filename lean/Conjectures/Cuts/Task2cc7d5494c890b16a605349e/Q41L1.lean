import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41Part

namespace PrimeAP.Q41L1
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 41 := by decide

private theorem hd_1_k1 : (1 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k1_val : {v : List ℕ // v = initFromChunks 41 1 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k1 : List ℕ := d1_k1_val.val
theorem d1_k1_ok : DivOK3 hm hd_1_k1 1 d1_k1 := by
  have hraw : DivOK3 hm hd_1_k1 1 (initFromChunks 41 1 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_1_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d1_k1
  rw [d1_k1_val.property]
  exact hraw

private theorem hd_2_k1 : (2 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k1_val : {v : List ℕ // v = initFromChunks 41 2 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k1 : List ℕ := d2_k1_val.val
theorem d2_k1_ok : DivOK3 hm hd_2_k1 1 d2_k1 := by
  have hraw : DivOK3 hm hd_2_k1 1 (initFromChunks 41 2 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_2_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d2_k1
  rw [d2_k1_val.property]
  exact hraw

private theorem hd_4_k1 : (4 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d4_k1_val : {v : List ℕ // v = initFromChunks 41 4 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d4_k1 : List ℕ := d4_k1_val.val
theorem d4_k1_ok : DivOK3 hm hd_4_k1 1 d4_k1 := by
  have hraw : DivOK3 hm hd_4_k1 1 (initFromChunks 41 4 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_4_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d4_k1
  rw [d4_k1_val.property]
  exact hraw

private theorem hd_5_k1 : (5 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k1_val : {v : List ℕ // v = initFromChunks 41 5 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k1 : List ℕ := d5_k1_val.val
theorem d5_k1_ok : DivOK3 hm hd_5_k1 1 d5_k1 := by
  have hraw : DivOK3 hm hd_5_k1 1 (initFromChunks 41 5 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_5_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d5_k1
  rw [d5_k1_val.property]
  exact hraw

private theorem hd_8_k1 : (8 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d8_k1_val : {v : List ℕ // v = initFromChunks 41 8 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d8_k1 : List ℕ := d8_k1_val.val
theorem d8_k1_ok : DivOK3 hm hd_8_k1 1 d8_k1 := by
  have hraw : DivOK3 hm hd_8_k1 1 (initFromChunks 41 8 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_8_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d8_k1
  rw [d8_k1_val.property]
  exact hraw

private theorem hd_10_k1 : (10 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k1_val : {v : List ℕ // v = initFromChunks 41 10 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k1 : List ℕ := d10_k1_val.val
theorem d10_k1_ok : DivOK3 hm hd_10_k1 1 d10_k1 := by
  have hraw : DivOK3 hm hd_10_k1 1 (initFromChunks 41 10 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_10_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d10_k1
  rw [d10_k1_val.property]
  exact hraw

private theorem hd_20_k1 : (20 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d20_k1_val : {v : List ℕ // v = initFromChunks 41 20 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d20_k1 : List ℕ := d20_k1_val.val
theorem d20_k1_ok : DivOK3 hm hd_20_k1 1 d20_k1 := by
  have hraw : DivOK3 hm hd_20_k1 1 (initFromChunks 41 20 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_20_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d20_k1
  rw [d20_k1_val.property]
  exact hraw

private theorem hd_40_k1 : (40 : ℕ) ∣ size 41 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d40_k1_val : {v : List ℕ // v = initFromChunks 41 40 PrimeAP.Q41Part.chunks} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d40_k1 : List ℕ := d40_k1_val.val
theorem d40_k1_ok : DivOK3 hm hd_40_k1 1 d40_k1 := by
  have hraw : DivOK3 hm hd_40_k1 1 (initFromChunks 41 40 PrimeAP.Q41Part.chunks) :=
    initFromChunks_divOK hm hd_40_k1 PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41Part.chunks_cover
  unfold d40_k1
  rw [d40_k1_val.property]
  exact hraw

end PrimeAP.Q41L1
