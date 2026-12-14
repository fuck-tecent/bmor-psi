import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31LA

namespace PrimeAP.Q31LB
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 31 := by decide

private theorem divs_cases : ∀ d : Fin 31, d.val ∣ size 31 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 10 ∨ d.val = 15 ∨ d.val = 30 := by
  decide +kernel

private theorem hd_1_k3 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k3_val : {v : List ℕ // v = mulFromChunksL3 31 1 0 1 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d1_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k3 : List ℕ := d1_k3_val.val
theorem d1_k3_ok : DivOK3 hm hd_1_k3 3 d1_k3 := by
  have hraw : DivOK3 hm hd_1_k3 3 (mulFromChunksL3 31 1 0 1 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d1_k2) :=
    mulFromChunksL3_divOK hm hd_1_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d1_k2 PrimeAP.Q31LA.d1_k2_ok
  unfold d1_k3
  rw [d1_k3_val.property]
  exact hraw

private theorem hd_2_k3 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k3_val : {v : List ℕ // v = mulFromChunksL3 31 2 0 1 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d2_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k3 : List ℕ := d2_k3_val.val
theorem d2_k3_ok : DivOK3 hm hd_2_k3 3 d2_k3 := by
  have hraw : DivOK3 hm hd_2_k3 3 (mulFromChunksL3 31 2 0 1 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d2_k2) :=
    mulFromChunksL3_divOK hm hd_2_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d2_k2 PrimeAP.Q31LA.d2_k2_ok
  unfold d2_k3
  rw [d2_k3_val.property]
  exact hraw

private theorem hd_3_k3 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k3_val : {v : List ℕ // v = mulFromChunksL3 31 3 0 2 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d3_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k3 : List ℕ := d3_k3_val.val
theorem d3_k3_ok : DivOK3 hm hd_3_k3 3 d3_k3 := by
  have hraw : DivOK3 hm hd_3_k3 3 (mulFromChunksL3 31 3 0 2 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d3_k2) :=
    mulFromChunksL3_divOK hm hd_3_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d3_k2 PrimeAP.Q31LA.d3_k2_ok
  unfold d3_k3
  rw [d3_k3_val.property]
  exact hraw

private theorem hd_5_k3 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k3_val : {v : List ℕ // v = mulFromChunksL3 31 5 0 4 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d5_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k3 : List ℕ := d5_k3_val.val
theorem d5_k3_ok : DivOK3 hm hd_5_k3 3 d5_k3 := by
  have hraw : DivOK3 hm hd_5_k3 3 (mulFromChunksL3 31 5 0 4 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d5_k2) :=
    mulFromChunksL3_divOK hm hd_5_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d5_k2 PrimeAP.Q31LA.d5_k2_ok
  unfold d5_k3
  rw [d5_k3_val.property]
  exact hraw

private theorem hd_6_k3 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k3_val : {v : List ℕ // v = mulFromChunksL3 31 6 0 2 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d6_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k3 : List ℕ := d6_k3_val.val
theorem d6_k3_ok : DivOK3 hm hd_6_k3 3 d6_k3 := by
  have hraw : DivOK3 hm hd_6_k3 3 (mulFromChunksL3 31 6 0 2 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d6_k2) :=
    mulFromChunksL3_divOK hm hd_6_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d6_k2 PrimeAP.Q31LA.d6_k2_ok
  unfold d6_k3
  rw [d6_k3_val.property]
  exact hraw

private theorem hd_10_k3 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k3_val : {v : List ℕ // v = mulFromChunksL3 31 10 0 4 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d10_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k3 : List ℕ := d10_k3_val.val
theorem d10_k3_ok : DivOK3 hm hd_10_k3 3 d10_k3 := by
  have hraw : DivOK3 hm hd_10_k3 3 (mulFromChunksL3 31 10 0 4 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d10_k2) :=
    mulFromChunksL3_divOK hm hd_10_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d10_k2 PrimeAP.Q31LA.d10_k2_ok
  unfold d10_k3
  rw [d10_k3_val.property]
  exact hraw

private theorem hd_15_k3 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k3_val : {v : List ℕ // v = mulFromChunksL3 31 15 0 8 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d15_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k3 : List ℕ := d15_k3_val.val
theorem d15_k3_ok : DivOK3 hm hd_15_k3 3 d15_k3 := by
  have hraw : DivOK3 hm hd_15_k3 3 (mulFromChunksL3 31 15 0 8 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d15_k2) :=
    mulFromChunksL3_divOK hm hd_15_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d15_k2 PrimeAP.Q31LA.d15_k2_ok
  unfold d15_k3
  rw [d15_k3_val.property]
  exact hraw

private theorem hd_30_k3 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k3_val : {v : List ℕ // v = mulFromChunksL3 31 30 0 8 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d30_k2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k3 : List ℕ := d30_k3_val.val
theorem d30_k3_ok : DivOK3 hm hd_30_k3 3 d30_k3 := by
  have hraw : DivOK3 hm hd_30_k3 3 (mulFromChunksL3 31 30 0 8 PrimeAP.Q31Part.chunks PrimeAP.Q31LA.d30_k2) :=
    mulFromChunksL3_divOK hm hd_30_k3 PrimeAP.Q31Part.chunks PrimeAP.Q31Part.chunks_ok PrimeAP.Q31Part.chunks_cover PrimeAP.Q31LA.d30_k2 PrimeAP.Q31LA.d30_k2_ok
  unfold d30_k3
  rw [d30_k3_val.property]
  exact hraw

noncomputable def L3 : List (ℕ × List ℕ) := [(1, d1_k3), (2, d2_k3), (3, d3_k3), (5, d5_k3), (6, d6_k3), (10, d10_k3), (15, d15_k3), (30, d30_k3)]

theorem L3_valid : ValidLayer3 hm 3 (evalLayer L3) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k3_ok
  · exact d2_k3_ok
  · exact d3_k3_ok
  · exact d5_k3_ok
  · exact d6_k3_ok
  · exact d10_k3_ok
  · exact d15_k3_ok
  · exact d30_k3_ok

private theorem hd_1_k4 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k4_val : {v : List ℕ // v = mulLayerSlice3 31 1 4 0 1 true (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LA.d1_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k4 : List ℕ := d1_k4_val.val
theorem d1_k4_ok : DivOK3 hm hd_1_k4 4 d1_k4 := by
  have hraw : DivOK3 hm hd_1_k4 4 (mulLayerSlice3 31 1 4 0 1 true (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LA.d1_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_1_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (fun _ => rfl) PrimeAP.Q31LA.d1_k2_ok PrimeAP.Q31LA.d1_k2_ok
  unfold d1_k4
  rw [d1_k4_val.property]
  exact hraw

private theorem hd_2_k4 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k4_val : {v : List ℕ // v = mulLayerSlice3 31 2 4 0 1 true (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LA.d2_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k4 : List ℕ := d2_k4_val.val
theorem d2_k4_ok : DivOK3 hm hd_2_k4 4 d2_k4 := by
  have hraw : DivOK3 hm hd_2_k4 4 (mulLayerSlice3 31 2 4 0 1 true (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LA.d2_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_2_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (fun _ => rfl) PrimeAP.Q31LA.d2_k2_ok PrimeAP.Q31LA.d2_k2_ok
  unfold d2_k4
  rw [d2_k4_val.property]
  exact hraw

private theorem hd_3_k4 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k4_val : {v : List ℕ // v = mulLayerSlice3 31 3 4 0 2 true (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LA.d3_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k4 : List ℕ := d3_k4_val.val
theorem d3_k4_ok : DivOK3 hm hd_3_k4 4 d3_k4 := by
  have hraw : DivOK3 hm hd_3_k4 4 (mulLayerSlice3 31 3 4 0 2 true (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LA.d3_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_3_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (fun _ => rfl) PrimeAP.Q31LA.d3_k2_ok PrimeAP.Q31LA.d3_k2_ok
  unfold d3_k4
  rw [d3_k4_val.property]
  exact hraw

private theorem hd_5_k4 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k4_val : {v : List ℕ // v = mulLayerSlice3 31 5 4 0 4 true (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LA.d5_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k4 : List ℕ := d5_k4_val.val
theorem d5_k4_ok : DivOK3 hm hd_5_k4 4 d5_k4 := by
  have hraw : DivOK3 hm hd_5_k4 4 (mulLayerSlice3 31 5 4 0 4 true (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LA.d5_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_5_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (fun _ => rfl) PrimeAP.Q31LA.d5_k2_ok PrimeAP.Q31LA.d5_k2_ok
  unfold d5_k4
  rw [d5_k4_val.property]
  exact hraw

private theorem hd_6_k4 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k4_val : {v : List ℕ // v = mulLayerSlice3 31 6 4 0 2 true (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LA.d6_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k4 : List ℕ := d6_k4_val.val
theorem d6_k4_ok : DivOK3 hm hd_6_k4 4 d6_k4 := by
  have hraw : DivOK3 hm hd_6_k4 4 (mulLayerSlice3 31 6 4 0 2 true (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LA.d6_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_6_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (fun _ => rfl) PrimeAP.Q31LA.d6_k2_ok PrimeAP.Q31LA.d6_k2_ok
  unfold d6_k4
  rw [d6_k4_val.property]
  exact hraw

private theorem hd_10_k4 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k4_val : {v : List ℕ // v = mulLayerSlice3 31 10 4 0 4 true (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LA.d10_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k4 : List ℕ := d10_k4_val.val
theorem d10_k4_ok : DivOK3 hm hd_10_k4 4 d10_k4 := by
  have hraw : DivOK3 hm hd_10_k4 4 (mulLayerSlice3 31 10 4 0 4 true (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LA.d10_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_10_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (fun _ => rfl) PrimeAP.Q31LA.d10_k2_ok PrimeAP.Q31LA.d10_k2_ok
  unfold d10_k4
  rw [d10_k4_val.property]
  exact hraw

private theorem hd_15_k4 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k4_val : {v : List ℕ // v = mulLayerSlice3 31 15 4 0 8 true (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LA.d15_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k4 : List ℕ := d15_k4_val.val
theorem d15_k4_ok : DivOK3 hm hd_15_k4 4 d15_k4 := by
  have hraw : DivOK3 hm hd_15_k4 4 (mulLayerSlice3 31 15 4 0 8 true (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LA.d15_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_15_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (fun _ => rfl) PrimeAP.Q31LA.d15_k2_ok PrimeAP.Q31LA.d15_k2_ok
  unfold d15_k4
  rw [d15_k4_val.property]
  exact hraw

private theorem hd_30_k4 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k4_val : {v : List ℕ // v = mulLayerSlice3 31 30 4 0 8 true (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LA.d30_k2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k4 : List ℕ := d30_k4_val.val
theorem d30_k4_ok : DivOK3 hm hd_30_k4 4 d30_k4 := by
  have hraw : DivOK3 hm hd_30_k4 4 (mulLayerSlice3 31 30 4 0 8 true (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LA.d30_k2)) :=
    mulLayer3_divOK (a := 2) (b := 2) hm hd_30_k4 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (fun _ => rfl) PrimeAP.Q31LA.d30_k2_ok PrimeAP.Q31LA.d30_k2_ok
  unfold d30_k4
  rw [d30_k4_val.property]
  exact hraw

noncomputable def L4 : List (ℕ × List ℕ) := [(1, d1_k4), (2, d2_k4), (3, d3_k4), (5, d5_k4), (6, d6_k4), (10, d10_k4), (15, d15_k4), (30, d30_k4)]

theorem L4_valid : ValidLayer3 hm 4 (evalLayer L4) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k4_ok
  · exact d2_k4_ok
  · exact d3_k4_ok
  · exact d5_k4_ok
  · exact d6_k4_ok
  · exact d10_k4_ok
  · exact d15_k4_ok
  · exact d30_k4_ok

end PrimeAP.Q31LB
