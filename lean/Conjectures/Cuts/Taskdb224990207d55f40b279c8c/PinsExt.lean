import Conjectures.Cuts.Task1e6f865cb896baafce502f88.R17Registers
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

namespace Even4AP.PinsExt
open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.BinTransfer PrimePowerAP.Thresholds PrimePowerAP.GridTree
open PrimePowerAP.KnotGrid PrimePowerAP.RangeEnvelope

private theorem idx_node {q i : ℕ} (h : q = 9 ∨ q = 25 ∨ q = 49) :
    4 * (origin q + i) + phase q = Mesh.nodeBin q i := by
  have hst : 4 * origin q + phase q = Mesh.startBin q := by
    rcases h with rfl | rfl | rfl <;> decide
  unfold Mesh.nodeBin
  omega

private theorem separatedExt {q j : ℕ} (hm : PrimePowerAP.HistBank.Good q) (hj : Mesh.startBin q ≤ j) :
    ideal (Mesh.rate q) j < ideal (Mesh.rate q) (j + 1) := by
  let R := Mesh.rate q
  let Y := Real.exp ((j : ℝ) / (R : ℕ))
  have rp : (0 : ℝ) < (R : ℕ) := Nat.cast_pos.mpr R.2
  have base : Edges.scale * (R : ℕ) ≤ (atIndex (Mesh.seed q) (Mesh.startBin q)).1 := by
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  have cover := (atIndex_covers (seed_ok hm) (Mesh.startBin q)).1
  have lb : (R : ℕ) ≤ Real.exp ((Mesh.startBin q : ℝ) / (R : ℕ)) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Edges.scale by norm_num)
    exact (show (Edges.scale : ℝ) * (R : ℕ) ≤ (atIndex (Mesh.seed q) (Mesh.startBin q)).1 by exact_mod_cast base).trans cover
  have rise : ((R : ℕ) : ℝ) ≤ Y := lb.trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) rp.le))
  have t : (1 : ℝ) ≤ Y / (R : ℕ) := (one_le_div₀ rp).mpr rise
  have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / ((R : ℕ) : ℝ))) (show 0 ≤ Y from (Real.exp_pos _).le)
  have ex : Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ)) = Y * Real.exp (1 / ((R : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
  have gap : Y + 1 ≤ Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ)) := by
    rw [ex]; calc
      _ ≤ Y + Y / (R : ℕ) := by linarith only [t]
      _ = Y * (1 / ((R : ℕ) : ℝ) + 1) := by ring
      _ ≤ _ := step
  exact_mod_cast ((Nat.ceil_lt_add_one (show 0 ≤ Y from (Real.exp_pos _).le)).trans_le
    (gap.trans (Nat.le_ceil _)) : (⌈Y⌉₊ : ℝ) < ⌈Real.exp (((j + 1 : ℕ) : ℝ) / (R : ℕ))⌉₊)

private theorem exactFactsExt {q j : ℕ} (hm : PrimePowerAP.HistBank.Good q) (hj : Mesh.startBin q ≤ j)
    (a : exactEdge (atIndex (Mesh.seed q) j) = true) (b : exactEdge (atIndex (Mesh.seed q) (j + 1)) = true) :
    EdgeFacts q j := by
  have e : endAt q j = ideal (Mesh.rate q) j := by rw [endAt, quick_eq]; exact terminal hm a
  have sep : Edges.up (atIndex (Mesh.seed q) j).1 < Edges.up (atIndex (Mesh.seed q) (j + 1)).1 := by
    rw [terminal hm a, terminal hm b]; exact separatedExt hm hj
  have pos : 0 < endAt q j := by rw [e]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have pinOk : Registers.pin q (endAt q j) j = true := by
    simp only [Registers.pin, endAt, quick_eq, a, b, Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true_iff, le_refl, and_true, true_and]
    exact sep
  exact ⟨e, Registers.pin_sound hm pos pinOk, pinOk⟩

private theorem pinsExtend {r N0 N1 ts tn : ℕ}
    (hm_base : r = 9 ∨ r = 25 ∨ r = 49)
    (maxJ : Mesh.nodeBin r N1 + 1 < 2 ^ (TileEdges.depth r))
    (hlo : 256 * ts ≤ Mesh.nodeBin r (N0 + 1))
    (hhi : Mesh.nodeBin r N1 + 1 < 256 * (ts + tn))
    (hprev : Pins r (origin r) (N0 + 1))
    (htail : Tiles r ts tn) :
    Pins r (origin r) (N1 + 1) := by
  have hm : PrimePowerAP.HistBank.Good r := by
    rcases hm_base with rfl | rfl | rfl <;> decide
  intro v hv_lo hv_hi
  by_cases hlt : v < origin r + (N0 + 1)
  · exact hprev v hv_lo hlt
  · let i := v - origin r
    have hi0 : N0 + 1 ≤ i := by dsimp [i]; omega
    have hi1 : i ≤ N1 := by dsimp [i]; omega
    have hv_eq : v = origin r + i := by dsimp [i]; omega
    rw [hv_eq, idx_node hm_base]
    have hstart : Mesh.startBin r ≤ Mesh.nodeBin r i := Nat.le_add_right ..
    have edge : ∀ {j : ℕ}, Mesh.nodeBin r (N0 + 1) ≤ j → j ≤ Mesh.nodeBin r N1 + 1 →
        exactEdge (atIndex (Mesh.seed r) j) = true := by
      intro j hj0 hj1
      have mid := htail (j / 256) (by omega) (by omega)
      have e : 256 * (j / 256) + Nat.mod j 256 = j := Nat.div_add_mod ..
      have res := buffered_exact (i := Nat.mod j 256) hm (Nat.mod_lt j (by decide : 0 < 256))
        (by rw [e]; exact hj1.trans_lt maxJ) mid
      rwa [e] at res
    exact exactFactsExt hm hstart
      (edge (by unfold Mesh.nodeBin; omega) (by unfold Mesh.nodeBin; omega))
      (edge (by unfold Mesh.nodeBin; omega) (by unfold Mesh.nodeBin; omega))

namespace Pins9Tail
set_option maxHeartbeats 0 in
private theorem t0 : Tiles 9 61088 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t1 : Tiles 9 61152 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t2 : Tiles 9 61216 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t3 : Tiles 9 61280 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t4 : Tiles 9 61344 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t5 : Tiles 9 61408 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t6 : Tiles 9 61472 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t7 : Tiles 9 61536 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t8 : Tiles 9 61600 28 := tileBatch (by decide +kernel)
private theorem u0x0 : Tiles 9 61088 128 := tileJoin t0 t1
private theorem u0x1 : Tiles 9 61216 128 := tileJoin t2 t3
private theorem u0x2 : Tiles 9 61344 128 := tileJoin t4 t5
private theorem u0x3 : Tiles 9 61472 128 := tileJoin t6 t7
private theorem u1x0 : Tiles 9 61088 256 := tileJoin u0x0 u0x1
private theorem u1x1 : Tiles 9 61344 256 := tileJoin u0x2 u0x3
private theorem u2x0 : Tiles 9 61088 512 := tileJoin u1x0 u1x1
private theorem u3x0 : Tiles 9 61088 540 := tileJoin u2x0 t8

theorem pinsExt : Pins 9 (KnotGrid.origin 9) (322496 + 1) :=
  pinsExtend (by decide) (by decide) (by decide) (by decide) CompositeAP.SharedPins.pins19 u3x0

end Pins9Tail

namespace Pins25Tail
set_option maxHeartbeats 0 in
private theorem t0 : Tiles 25 30544 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t1 : Tiles 25 30608 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t2 : Tiles 25 30672 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t3 : Tiles 25 30736 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t4 : Tiles 25 30800 19 := tileBatch (by decide +kernel)
private theorem u0x0 : Tiles 25 30544 128 := tileJoin t0 t1
private theorem u0x1 : Tiles 25 30672 128 := tileJoin t2 t3
private theorem u1x0 : Tiles 25 30544 256 := tileJoin u0x0 u0x1
private theorem u2x0 : Tiles 25 30544 275 := tileJoin u1x0 t4

theorem pinsExt : Pins 25 (KnotGrid.origin 25) (161527 + 1) :=
  pinsExtend (by decide) (by decide) (by decide) (by decide) CompositeAP.SharedPins.pins18 u2x0

end Pins25Tail

namespace Pins49Tail
set_option maxHeartbeats 0 in
private theorem t0 : Tiles 49 15272 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t1 : Tiles 49 15336 64 := tileBatch (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem t2 : Tiles 49 15400 10 := tileBatch (by decide +kernel)
private theorem u0x0 : Tiles 49 15272 128 := tileJoin t0 t1
private theorem u1x0 : Tiles 49 15272 138 := tileJoin u0x0 t2

theorem pinsExt : Pins 49 (KnotGrid.origin 49) (80792 + 1) :=
  pinsExtend (by decide) (by decide) (by decide) (by decide) CompositeAP.SharedPins.pins17 u1x0

end Pins49Tail

theorem pinsOf20 {q : ℕ} (hm : Even4AP.Good20 q) :
    Pins (Even4AP.refMod q) (KnotGrid.origin (Even4AP.refMod q)) (Even4AP.cellCount q + 1) := by
  have hle : Even4AP.cellCount q ≤
      (if Even4AP.refMod q = 9 then 322496 else if Even4AP.refMod q = 25 then 161527 else 80792) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr : Even4AP.refMod q = 9 ∨ Even4AP.refMod q = 25 ∨ Even4AP.refMod q = 49 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hr with h9 | h25 | h49
  · rw [h9] at hle ⊢
    intro v hv0 hv1
    exact Pins9Tail.pinsExt v hv0 (by simp at hle; omega)
  · rw [h25] at hle ⊢
    intro v hv0 hv1
    exact Pins25Tail.pinsExt v hv0 (by simp at hle; omega)
  · rw [h49] at hle ⊢
    intro v hv0 hv1
    exact Pins49Tail.pinsExt v hv0 (by simp at hle; omega)

end Even4AP.PinsExt
