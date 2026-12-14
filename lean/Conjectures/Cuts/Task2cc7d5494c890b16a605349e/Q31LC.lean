import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q31LB

namespace PrimeAP.Q31LC
open PrimePowerAP PrimeAP.Group3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 31 := by decide

private theorem divs_cases : ∀ d : Fin 31, d.val ∣ size 31 → d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 10 ∨ d.val = 15 ∨ d.val = 30 := by
  decide +kernel

private theorem hd_1_k5 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k5_val : {v : List ℕ // v = mulLayerSlice3 31 1 5 0 1 false (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k5 : List ℕ := d1_k5_val.val
theorem d1_k5_ok : DivOK3 hm hd_1_k5 5 d1_k5 := by
  have hraw : DivOK3 hm hd_1_k5 5 (mulLayerSlice3 31 1 5 0 1 false (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LB.d1_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_1_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d1_k2) (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (by simp) PrimeAP.Q31LA.d1_k2_ok PrimeAP.Q31LB.d1_k3_ok
  unfold d1_k5
  rw [d1_k5_val.property]
  exact hraw

private theorem hd_2_k5 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k5_val : {v : List ℕ // v = mulLayerSlice3 31 2 5 0 1 false (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k5 : List ℕ := d2_k5_val.val
theorem d2_k5_ok : DivOK3 hm hd_2_k5 5 d2_k5 := by
  have hraw : DivOK3 hm hd_2_k5 5 (mulLayerSlice3 31 2 5 0 1 false (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LB.d2_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_2_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d2_k2) (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (by simp) PrimeAP.Q31LA.d2_k2_ok PrimeAP.Q31LB.d2_k3_ok
  unfold d2_k5
  rw [d2_k5_val.property]
  exact hraw

private theorem hd_3_k5 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k5_val : {v : List ℕ // v = mulLayerSlice3 31 3 5 0 2 false (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k5 : List ℕ := d3_k5_val.val
theorem d3_k5_ok : DivOK3 hm hd_3_k5 5 d3_k5 := by
  have hraw : DivOK3 hm hd_3_k5 5 (mulLayerSlice3 31 3 5 0 2 false (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LB.d3_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_3_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d3_k2) (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (by simp) PrimeAP.Q31LA.d3_k2_ok PrimeAP.Q31LB.d3_k3_ok
  unfold d3_k5
  rw [d3_k5_val.property]
  exact hraw

private theorem hd_5_k5 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k5_val : {v : List ℕ // v = mulLayerSlice3 31 5 5 0 4 false (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k5 : List ℕ := d5_k5_val.val
theorem d5_k5_ok : DivOK3 hm hd_5_k5 5 d5_k5 := by
  have hraw : DivOK3 hm hd_5_k5 5 (mulLayerSlice3 31 5 5 0 4 false (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LB.d5_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_5_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d5_k2) (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (by simp) PrimeAP.Q31LA.d5_k2_ok PrimeAP.Q31LB.d5_k3_ok
  unfold d5_k5
  rw [d5_k5_val.property]
  exact hraw

private theorem hd_6_k5 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k5_val : {v : List ℕ // v = mulLayerSlice3 31 6 5 0 2 false (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k5 : List ℕ := d6_k5_val.val
theorem d6_k5_ok : DivOK3 hm hd_6_k5 5 d6_k5 := by
  have hraw : DivOK3 hm hd_6_k5 5 (mulLayerSlice3 31 6 5 0 2 false (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LB.d6_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_6_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d6_k2) (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (by simp) PrimeAP.Q31LA.d6_k2_ok PrimeAP.Q31LB.d6_k3_ok
  unfold d6_k5
  rw [d6_k5_val.property]
  exact hraw

private theorem hd_10_k5 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k5_val : {v : List ℕ // v = mulLayerSlice3 31 10 5 0 4 false (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k5 : List ℕ := d10_k5_val.val
theorem d10_k5_ok : DivOK3 hm hd_10_k5 5 d10_k5 := by
  have hraw : DivOK3 hm hd_10_k5 5 (mulLayerSlice3 31 10 5 0 4 false (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LB.d10_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_10_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d10_k2) (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (by simp) PrimeAP.Q31LA.d10_k2_ok PrimeAP.Q31LB.d10_k3_ok
  unfold d10_k5
  rw [d10_k5_val.property]
  exact hraw

private theorem hd_15_k5 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k5_val : {v : List ℕ // v = mulLayerSlice3 31 15 5 0 8 false (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LB.d15_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k5 : List ℕ := d15_k5_val.val
theorem d15_k5_ok : DivOK3 hm hd_15_k5 5 d15_k5 := by
  have hraw : DivOK3 hm hd_15_k5 5 (mulLayerSlice3 31 15 5 0 8 false (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LB.d15_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_15_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d15_k2) (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (by simp) PrimeAP.Q31LA.d15_k2_ok PrimeAP.Q31LB.d15_k3_ok
  unfold d15_k5
  rw [d15_k5_val.property]
  exact hraw

private theorem hd_30_k5 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k5_val : {v : List ℕ // v = mulLayerSlice3 31 30 5 0 8 false (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LB.d30_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k5 : List ℕ := d30_k5_val.val
theorem d30_k5_ok : DivOK3 hm hd_30_k5 5 d30_k5 := by
  have hraw : DivOK3 hm hd_30_k5 5 (mulLayerSlice3 31 30 5 0 8 false (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LB.d30_k3)) :=
    mulLayer3_divOK (a := 2) (b := 3) hm hd_30_k5 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LA.d30_k2) (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (by simp) PrimeAP.Q31LA.d30_k2_ok PrimeAP.Q31LB.d30_k3_ok
  unfold d30_k5
  rw [d30_k5_val.property]
  exact hraw

noncomputable def L5 : List (ℕ × List ℕ) := [(1, d1_k5), (2, d2_k5), (3, d3_k5), (5, d5_k5), (6, d6_k5), (10, d10_k5), (15, d15_k5), (30, d30_k5)]

theorem L5_valid : ValidLayer3 hm 5 (evalLayer L5) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k5_ok
  · exact d2_k5_ok
  · exact d3_k5_ok
  · exact d5_k5_ok
  · exact d6_k5_ok
  · exact d10_k5_ok
  · exact d15_k5_ok
  · exact d30_k5_ok

private theorem hd_1_k6 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k6_val : {v : List ℕ // v = mulLayerSlice3 31 1 6 0 1 true (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k6 : List ℕ := d1_k6_val.val
theorem d1_k6_ok : DivOK3 hm hd_1_k6 6 d1_k6 := by
  have hraw : DivOK3 hm hd_1_k6 6 (mulLayerSlice3 31 1 6 0 1 true (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_1_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (fun _ => rfl) PrimeAP.Q31LB.d1_k3_ok PrimeAP.Q31LB.d1_k3_ok
  unfold d1_k6
  rw [d1_k6_val.property]
  exact hraw

private theorem hd_2_k6 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k6_val : {v : List ℕ // v = mulLayerSlice3 31 2 6 0 1 true (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k6 : List ℕ := d2_k6_val.val
theorem d2_k6_ok : DivOK3 hm hd_2_k6 6 d2_k6 := by
  have hraw : DivOK3 hm hd_2_k6 6 (mulLayerSlice3 31 2 6 0 1 true (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_2_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (fun _ => rfl) PrimeAP.Q31LB.d2_k3_ok PrimeAP.Q31LB.d2_k3_ok
  unfold d2_k6
  rw [d2_k6_val.property]
  exact hraw

private theorem hd_3_k6 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k6_val : {v : List ℕ // v = mulLayerSlice3 31 3 6 0 2 true (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k6 : List ℕ := d3_k6_val.val
theorem d3_k6_ok : DivOK3 hm hd_3_k6 6 d3_k6 := by
  have hraw : DivOK3 hm hd_3_k6 6 (mulLayerSlice3 31 3 6 0 2 true (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_3_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (fun _ => rfl) PrimeAP.Q31LB.d3_k3_ok PrimeAP.Q31LB.d3_k3_ok
  unfold d3_k6
  rw [d3_k6_val.property]
  exact hraw

private theorem hd_5_k6 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k6_val : {v : List ℕ // v = mulLayerSlice3 31 5 6 0 4 true (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k6 : List ℕ := d5_k6_val.val
theorem d5_k6_ok : DivOK3 hm hd_5_k6 6 d5_k6 := by
  have hraw : DivOK3 hm hd_5_k6 6 (mulLayerSlice3 31 5 6 0 4 true (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_5_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (fun _ => rfl) PrimeAP.Q31LB.d5_k3_ok PrimeAP.Q31LB.d5_k3_ok
  unfold d5_k6
  rw [d5_k6_val.property]
  exact hraw

private theorem hd_6_k6 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k6_val : {v : List ℕ // v = mulLayerSlice3 31 6 6 0 2 true (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k6 : List ℕ := d6_k6_val.val
theorem d6_k6_ok : DivOK3 hm hd_6_k6 6 d6_k6 := by
  have hraw : DivOK3 hm hd_6_k6 6 (mulLayerSlice3 31 6 6 0 2 true (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_6_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (fun _ => rfl) PrimeAP.Q31LB.d6_k3_ok PrimeAP.Q31LB.d6_k3_ok
  unfold d6_k6
  rw [d6_k6_val.property]
  exact hraw

private theorem hd_10_k6 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k6_val : {v : List ℕ // v = mulLayerSlice3 31 10 6 0 4 true (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k6 : List ℕ := d10_k6_val.val
theorem d10_k6_ok : DivOK3 hm hd_10_k6 6 d10_k6 := by
  have hraw : DivOK3 hm hd_10_k6 6 (mulLayerSlice3 31 10 6 0 4 true (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_10_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (fun _ => rfl) PrimeAP.Q31LB.d10_k3_ok PrimeAP.Q31LB.d10_k3_ok
  unfold d10_k6
  rw [d10_k6_val.property]
  exact hraw

private theorem hd_15_k6 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k6_val : {v : List ℕ // v = mulLayerSlice3 31 15 6 0 8 true (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k6 : List ℕ := d15_k6_val.val
theorem d15_k6_ok : DivOK3 hm hd_15_k6 6 d15_k6 := by
  have hraw : DivOK3 hm hd_15_k6 6 (mulLayerSlice3 31 15 6 0 8 true (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_15_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (fun _ => rfl) PrimeAP.Q31LB.d15_k3_ok PrimeAP.Q31LB.d15_k3_ok
  unfold d15_k6
  rw [d15_k6_val.property]
  exact hraw

private theorem hd_30_k6 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k6_val : {v : List ℕ // v = mulLayerSlice3 31 30 6 0 8 true (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k6 : List ℕ := d30_k6_val.val
theorem d30_k6_ok : DivOK3 hm hd_30_k6 6 d30_k6 := by
  have hraw : DivOK3 hm hd_30_k6 6 (mulLayerSlice3 31 30 6 0 8 true (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k3)) :=
    mulLayer3_divOK (a := 3) (b := 3) hm hd_30_k6 (by decide) (by decide) true (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (fun _ => rfl) PrimeAP.Q31LB.d30_k3_ok PrimeAP.Q31LB.d30_k3_ok
  unfold d30_k6
  rw [d30_k6_val.property]
  exact hraw

noncomputable def L6 : List (ℕ × List ℕ) := [(1, d1_k6), (2, d2_k6), (3, d3_k6), (5, d5_k6), (6, d6_k6), (10, d10_k6), (15, d15_k6), (30, d30_k6)]

theorem L6_valid : ValidLayer3 hm 6 (evalLayer L6) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k6_ok
  · exact d2_k6_ok
  · exact d3_k6_ok
  · exact d5_k6_ok
  · exact d6_k6_ok
  · exact d10_k6_ok
  · exact d15_k6_ok
  · exact d30_k6_ok

private theorem hd_1_k7 : (1 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d1_k7_val : {v : List ℕ // v = mulLayerSlice3 31 1 7 0 1 false (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d1_k7 : List ℕ := d1_k7_val.val
theorem d1_k7_ok : DivOK3 hm hd_1_k7 7 d1_k7 := by
  have hraw : DivOK3 hm hd_1_k7 7 (mulLayerSlice3 31 1 7 0 1 false (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_1_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d1_k3) (IntegerMachine.read PrimeAP.Q31LB.d1_k4) (by simp) PrimeAP.Q31LB.d1_k3_ok PrimeAP.Q31LB.d1_k4_ok
  unfold d1_k7
  rw [d1_k7_val.property]
  exact hraw

private theorem hd_2_k7 : (2 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d2_k7_val : {v : List ℕ // v = mulLayerSlice3 31 2 7 0 1 false (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d2_k7 : List ℕ := d2_k7_val.val
theorem d2_k7_ok : DivOK3 hm hd_2_k7 7 d2_k7 := by
  have hraw : DivOK3 hm hd_2_k7 7 (mulLayerSlice3 31 2 7 0 1 false (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_2_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d2_k3) (IntegerMachine.read PrimeAP.Q31LB.d2_k4) (by simp) PrimeAP.Q31LB.d2_k3_ok PrimeAP.Q31LB.d2_k4_ok
  unfold d2_k7
  rw [d2_k7_val.property]
  exact hraw

private theorem hd_3_k7 : (3 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d3_k7_val : {v : List ℕ // v = mulLayerSlice3 31 3 7 0 2 false (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d3_k7 : List ℕ := d3_k7_val.val
theorem d3_k7_ok : DivOK3 hm hd_3_k7 7 d3_k7 := by
  have hraw : DivOK3 hm hd_3_k7 7 (mulLayerSlice3 31 3 7 0 2 false (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_3_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d3_k3) (IntegerMachine.read PrimeAP.Q31LB.d3_k4) (by simp) PrimeAP.Q31LB.d3_k3_ok PrimeAP.Q31LB.d3_k4_ok
  unfold d3_k7
  rw [d3_k7_val.property]
  exact hraw

private theorem hd_5_k7 : (5 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d5_k7_val : {v : List ℕ // v = mulLayerSlice3 31 5 7 0 4 false (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d5_k7 : List ℕ := d5_k7_val.val
theorem d5_k7_ok : DivOK3 hm hd_5_k7 7 d5_k7 := by
  have hraw : DivOK3 hm hd_5_k7 7 (mulLayerSlice3 31 5 7 0 4 false (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_5_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d5_k3) (IntegerMachine.read PrimeAP.Q31LB.d5_k4) (by simp) PrimeAP.Q31LB.d5_k3_ok PrimeAP.Q31LB.d5_k4_ok
  unfold d5_k7
  rw [d5_k7_val.property]
  exact hraw

private theorem hd_6_k7 : (6 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d6_k7_val : {v : List ℕ // v = mulLayerSlice3 31 6 7 0 2 false (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d6_k7 : List ℕ := d6_k7_val.val
theorem d6_k7_ok : DivOK3 hm hd_6_k7 7 d6_k7 := by
  have hraw : DivOK3 hm hd_6_k7 7 (mulLayerSlice3 31 6 7 0 2 false (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_6_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d6_k3) (IntegerMachine.read PrimeAP.Q31LB.d6_k4) (by simp) PrimeAP.Q31LB.d6_k3_ok PrimeAP.Q31LB.d6_k4_ok
  unfold d6_k7
  rw [d6_k7_val.property]
  exact hraw

private theorem hd_10_k7 : (10 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d10_k7_val : {v : List ℕ // v = mulLayerSlice3 31 10 7 0 4 false (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d10_k7 : List ℕ := d10_k7_val.val
theorem d10_k7_ok : DivOK3 hm hd_10_k7 7 d10_k7 := by
  have hraw : DivOK3 hm hd_10_k7 7 (mulLayerSlice3 31 10 7 0 4 false (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_10_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d10_k3) (IntegerMachine.read PrimeAP.Q31LB.d10_k4) (by simp) PrimeAP.Q31LB.d10_k3_ok PrimeAP.Q31LB.d10_k4_ok
  unfold d10_k7
  rw [d10_k7_val.property]
  exact hraw

private theorem hd_15_k7 : (15 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d15_k7_val : {v : List ℕ // v = mulLayerSlice3 31 15 7 0 8 false (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d15_k7 : List ℕ := d15_k7_val.val
theorem d15_k7_ok : DivOK3 hm hd_15_k7 7 d15_k7 := by
  have hraw : DivOK3 hm hd_15_k7 7 (mulLayerSlice3 31 15 7 0 8 false (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_15_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d15_k3) (IntegerMachine.read PrimeAP.Q31LB.d15_k4) (by simp) PrimeAP.Q31LB.d15_k3_ok PrimeAP.Q31LB.d15_k4_ok
  unfold d15_k7
  rw [d15_k7_val.property]
  exact hraw

private theorem hd_30_k7 : (30 : ℕ) ∣ size 31 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def d30_k7_val : {v : List ℕ // v = mulLayerSlice3 31 30 7 0 8 false (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def d30_k7 : List ℕ := d30_k7_val.val
theorem d30_k7_ok : DivOK3 hm hd_30_k7 7 d30_k7 := by
  have hraw : DivOK3 hm hd_30_k7 7 (mulLayerSlice3 31 30 7 0 8 false (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k4)) :=
    mulLayer3_divOK (a := 3) (b := 4) hm hd_30_k7 (by decide) (by decide) false (IntegerMachine.read PrimeAP.Q31LB.d30_k3) (IntegerMachine.read PrimeAP.Q31LB.d30_k4) (by simp) PrimeAP.Q31LB.d30_k3_ok PrimeAP.Q31LB.d30_k4_ok
  unfold d30_k7
  rw [d30_k7_val.property]
  exact hraw

noncomputable def L7 : List (ℕ × List ℕ) := [(1, d1_k7), (2, d2_k7), (3, d3_k7), (5, d5_k7), (6, d6_k7), (10, d10_k7), (15, d15_k7), (30, d30_k7)]

theorem L7_valid : ValidLayer3 hm 7 (evalLayer L7) := by
  apply validLayer_of_list3 hm
  intro d hd
  have hlt : d < 31 := (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)
  rcases divs_cases ⟨d, hlt⟩ hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1_k7_ok
  · exact d2_k7_ok
  · exact d3_k7_ok
  · exact d5_k7_ok
  · exact d6_k7_ok
  · exact d10_k7_ok
  · exact d15_k7_ok
  · exact d30_k7_ok

end PrimeAP.Q31LC
