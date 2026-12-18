import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileSum
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileSmall
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileError
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileCharge

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileFinal.lean.
The last cut has moved to one third.
-/

/-! Asymptotic upper bound for a labelled prime-factor shell from the per-brick bound,
combining the grid charge bound, the tile sum, the index saving, and the edge estimate. -/

open Filter

namespace OC

private lemma tendsto_clog_two : Tendsto (Nat.clog 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun k => ⟨2 ^ k, fun L hL =>
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (hL.trans (Nat.le_pow_clog (by norm_num) L))⟩

theorem shell_bound (h : EXBrick.brickReady) {d : ℕ} (hd : 2 ≤ d) (hr : d+1 ≤ 11)
    {g : Fin (d+1) → ℕ} (hg : ∀ j, g j ≤ 4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in Filter.atTop, Even L →
      ((shell g L).card:ℝ) / WangSieve.H L ≤ 6.78273257 * mass g + ε := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hcharge⟩ :=
    ((eventually_gt_atTop 0).and (Tile.charge_bound hd hg he3)).exists
  filter_upwards [hcharge, Tile.shell_le g hn he3, Tile.site_clog,
    tendsto_clog_two.eventually h,
    tendsto_clog_two.eventually (Tile.retained_bound hr hg hn),
    tendsto_clog_two.eventually (Tile.indices_error hr he3)]
    with L hch hsh hsite hbrick hret herr hev
  have hs := hsite hev
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := hs.big; omega)
  have hH : 0 < WangSieve.H L :=
    div_pos (mul_pos (by linarith [WangSieve.sing_half L]) (zero_lt_one.trans hL))
      (pow_pos (Real.log_pos hL) 2)
  rw [div_le_iff₀ hH]
  calc
    ((shell g L).card : ℝ) ≤
        (6.78273257 * mass g + ε / 3) * WangSieve.H L +
        (ε / 3 + ε / 3) * WangSieve.H L := by
      linarith [hsh, hret L hs (hbrick L hs (d + 1) (by omega) hr), herr L hs,
        (div_le_iff₀ hH).mp hch]
    _ = (6.78273257 * mass g + ε) * WangSieve.H L := by ring

end OC
