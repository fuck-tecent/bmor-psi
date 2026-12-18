import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileBill
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolume
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccPiece
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccSliceCover

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileCharge.lean.
The last cut has moved to one third.
-/

/-! Divide the cost of the central window and of the two end windows
by the common singular factor. The grid limit is taken after the
prime-count estimates for each fixed grid. -/

open Finset Filter WangSieve
open scoped Classical
noncomputable section
namespace OC.Tile

variable {d : ℕ} {g : Fin (d+1) → ℕ}

private theorem window_bound (hd : 2 ≤ d) (hg : ∀ j, g j ≤ 4)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ((window g L a b n).card:ℝ) * Real.log L / L ≤ (b-a)*(mass g + e) + e := by
  have ht := (Grid.total_tendsto hd hg).eventually
    (eventually_lt_nhds (lt_add_of_pos_right (mass g) he))
  filter_upwards [Grid.window_cover hg,ht,eventually_gt_atTop 0] with n hc hm hn
  filter_upwards [hc,Grid.sum_bound g hn ha hab hb he,eventually_gt_atTop 1] with L hL hs hL'
  have hl : (1:ℝ) < L := by exact_mod_cast hL'
  have hcount : ((window g L a b n).card:ℝ) ≤
      ((∑ i ∈ Grid.active g n, Grid.piece L n i a b : ℕ) : ℝ) := by
    exact_mod_cast hL a b hb
  rw [div_le_iff₀ (zero_lt_one.trans hl)]
  refine (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hl.le)).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hab.le)) e)
    (Nat.cast_nonneg _)

private theorem normalize {L : ℕ} (hL : 1 < L) (hs : sing L ≠ 0) (x y : ℝ) :
    EXBrick.brPrice L * (6.778 * x + 2.222 * y) / H L =
      6.778 * (x * Real.log L / L) + 2.222 * (y * Real.log L / L) := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hl := Real.log_pos hL'
  have hpos := zero_lt_one.trans hL'
  unfold EXBrick.brPrice H
  field_simp

theorem charge_bound {d : ℕ} (hd : 2 ≤ d) {g : Fin (d+1) → ℕ} (hg : ∀ j, g j ≤ 4)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      charge g L n / WangSieve.H L ≤ 6.78273257 * mass g + ε := by
  have he' : 0 < ε / 100 := by positivity
  filter_upwards [window_bound hd hg (a:=0) (b:=1.0001) (by norm_num) (by norm_num)
      (by norm_num) he',
    window_bound hd hg (a:=0) (b:=0.00002) (by norm_num) (by norm_num) (by norm_num) he',
    window_bound hd hg (a:=0.9989) (b:=1.0001) (by norm_num) (by norm_num) (by norm_num) he']
    with n h0 h1 h2
  filter_upwards [h0,h1,h2,eventually_gt_atTop 1] with L h0 h1 h2 hL
  have hm := mass_nonneg hg
  by_cases hs : sing L = 0
  · rw [charge,EXBrick.brPrice,hs,zero_div,zero_mul,zero_div]
    positivity
  rw [charge,normalize hL hs]
  have hcard : ((outer g L n).card:ℝ) ≤
      ((window g L 0 0.00002 n).card:ℝ) + ((window g L 0.9989 1.0001 n).card:ℝ) := by
    unfold outer
    exact_mod_cast card_union_le (window g L 0 0.00002 n) (window g L 0.9989 1.0001 n)
  have hlog := Real.log_pos (by exact_mod_cast hL : (1:ℝ) < L)
  have ho := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hlog.le) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))
  rw [add_mul, add_div] at ho
  linarith only [he,hm,h0,h1,h2,ho]

end OC.Tile
end
