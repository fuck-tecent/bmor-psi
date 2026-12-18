import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTile

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileError.lean.
The last cut has moved to one third.
-/

/-! A logarithmic saving absorbs the number of tiles. The scale comparison
uses Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.Window
and the argument in CountPrice for the singular factor. -/

open Filter Finset BB.Blocks WangSieve
open Wang2.Pack (save)
namespace OC.Tile

theorem site_clog : ∀ᶠ L : ℕ in atTop, Even L → Site (Nat.clog 2 L) L := by
  filter_upwards [eventually_ge_atTop 8] with L hL hev
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds (show 1 < L by omega)
  exact ⟨hev,hl,hu,hL⟩

private lemma indices_card {r k : ℕ} (hr : r ≤ 11)
    (ht : 3000000 ≤ Real.log ((2^k : ℕ):ℝ)) :
    ((indices r k).card : ℝ) ≤ Real.log ((2^k : ℕ):ℝ)^27 := by
  let X := Real.log ((2^k : ℕ):ℝ)
  have hX : 3000000 ≤ X := ht
  have hk : (k:ℝ) ≤ 2*X := by
    unfold X
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) (Nat.cast_nonneg k)]
  have hbase : (↑(k*1000000+1:ℕ):ℝ) ≤ X^2 := by
    push_cast
    linarith only [hk,hX,mul_le_mul_of_nonneg_right hX (show 0 ≤ X by linarith)]
  rw [indices,Fintype.card_piFinset_const,card_range,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hbase r).trans
    ((pow_mul X 2 r).symm.le.trans (pow_le_pow_right₀ (by linarith : 1 ≤ X) (by omega)))

private lemma price_compare {k L : ℕ} (s : Site k L) :
    save (2^k) 2 ≤ 4 * H L := by
  have h : (1:ℝ) < L := by exact_mod_cast (show 1 < L by have := s.big; omega)
  have hlog := Real.log_pos h
  have hs := Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr s.high)
  have hu : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  have hl : ((2^k:ℕ):ℝ) ≤ 4*(sing L * L) := by
    linarith only [hu,mul_le_mul_of_nonneg_right (sing_half L) (Nat.cast_nonneg L)]
  rw [H, ← mul_div_assoc]
  exact div_le_div₀ ((Nat.cast_nonneg _).trans hl) hl (by positivity)
    (pow_le_pow_left₀ hlog.le hs 2)

theorem indices_error {r : ℕ} (hr : r ≤ 11) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ((indices r k).card:ℝ) * save (2^k) 30 ≤ ε * H L := by
  filter_upwards [logs.eventually_ge_atTop 3000000,logs.eventually_ge_atTop (4/ε)]
    with k ht he' L s
  have hp : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right (indices_card hr ht) (save_nonneg _ _)) ?_
  rw [show 30 = 3+27 from rfl,save_scale hp 3 27]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  calc
    _ ≤ (Real.log ((2^k:ℕ):ℝ)*ε) * save (2^k) 3 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp he') (save_nonneg _ _)
    _ = ε * save (2^k) 2 := by
      rw [mul_comm _ ε,mul_assoc,← save_scale hp 2 1,pow_one]
    _ ≤ ε * (4 * H L) := mul_le_mul_of_nonneg_left (price_compare s) he.le
    _ = _ := by ring

end OC.Tile
