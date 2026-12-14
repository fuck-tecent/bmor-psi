import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBins

/-!
# Scale estimates for the ordered prime boxes

SPDX-License-Identifier: Apache-2.0
For each N take the next strictly larger dyadic endpoint. Powers of the
logarithm are absorbed into a fixed fraction of the available exponent gaps.
-/

noncomputable section
namespace ChenMass.Bins

open Filter

def level (N : ℕ) : ℕ := Nat.log 2 N + 1

abbrev height (k : ℕ) : ℝ := ((2^k : ℕ) : ℝ)
abbrev R (k : ℕ) : ℝ := Real.log (height k)

structure Good (k N : ℕ) : Prop where
  large : 1 < N
  high : N < 2^k
  low : 2^k ≤ 2*N
  logN : 1000000 ≤ Real.log (N:ℝ)
  room : 16 * (R k)^6 ≤ (N:ℝ)^(1/10000:ℝ)

theorem level_tendsto : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n : ℕ)] with N hN
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hN).trans (Nat.le_succ _)

theorem good_eventually : ∀ᶠ N : ℕ in atTop, Good (level N) N := by
  have hr := (isLittleO_log_rpow_rpow_atTop 6 (show (0:ℝ) < 1/10000 by norm_num)).def
    (show (0:ℝ) < 1/1024 by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000000,
    tendsto_natCast_atTop_atTop.eventually hr] with N hN hl h
  change 1000000 ≤ Real.log (N:ℝ) at hl
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hH : 2^level N ≤ 2*N := by
    rw [level, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have hhigh : N < 2^level N := Nat.lt_pow_succ_log_self (by decide) N
  refine ⟨hN, hhigh, hH, hl, ?_⟩
  have hbound : R (level N) ≤ 2 * Real.log (N:ℝ) := by
    have hm : height (level N) ≤ 2 * (N:ℝ) := by exact_mod_cast hH
    refine (Real.log_le_log (by unfold height; positivity) hm).trans ?_
    rw [Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_lt_d9]
  have hpos : 0 ≤ R (level N) := Real.log_nonneg (by unfold height; exact_mod_cast
    (show 1 ≤ 2^level N from (hN.le.trans hhigh.le)))
  change ‖Real.log (N:ℝ) ^ (6:ℝ)‖ ≤ 1/1024 * ‖(N:ℝ)^(1/10000:ℝ)‖ at h
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  have hh := pow_le_pow_left₀ hpos hbound 6
  rw [mul_pow] at hh
  linarith

namespace Good
variable {k N : ℕ} (h : Good k N)

theorem r_eq (k : ℕ) : R k = (k:ℝ) * Real.log 2 := by
  simp only [R, height, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem r_le (k : ℕ) : R k ≤ (k:ℝ) + 1 := by
  rw [r_eq]
  have hm := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k)
  linarith

include h

theorem height_le : height k ≤ 2*(N:ℝ) := by exact_mod_cast h.low
theorem height_ge : (N:ℝ) ≤ height k := by exact_mod_cast h.high.le
theorem npos : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans h.large)
theorem none : 1 < (N:ℝ) := by exact_mod_cast h.large
theorem log_le : Real.log (N:ℝ) ≤ R k := Real.log_le_log h.npos h.height_ge
theorem rbig : 1000000 ≤ R k := h.logN.trans h.log_le
theorem rpos : 0 < R k := by linarith [h.rbig]
theorem logpos : 0 < Real.log (N:ℝ) := by linarith [h.logN]

theorem k_le : (k:ℝ) + 1 ≤ 4 * R k := by
  have hm := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) k)
  rw [← r_eq] at hm
  linarith [h.rbig]

theorem den_ge : R k ^ 3 ≤ (denom k : ℝ) := by
  simp only [denom, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ h.rpos.le (r_le k) _

theorem den_le : (denom k : ℝ) ≤ R k ^ 6 := by
  have hm : (k:ℝ)+1 ≤ R k ^ 2 := h.k_le.trans (by nlinarith [h.rbig])
  simp only [denom, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [show 6 = 2*3 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hm _

theorem den16 : (16:ℝ) ≤ (denom k : ℝ) := by
  have hm := pow_le_pow_left₀ (by norm_num) h.rbig 3
  exact (show (16:ℝ) ≤ 1000000^3 by norm_num).trans (hm.trans h.den_ge)

theorem den16_nat : 16 ≤ denom k := by exact_mod_cast h.den16
theorem dpos : 0 < (denom k:ℝ) := by linarith [h.den16]

theorem slack {e : ℝ} (he : 1/10000 ≤ e) :
    16 * R k ^ 6 ≤ (N:ℝ)^e :=
  h.room.trans (Real.rpow_le_rpow_of_exponent_le h.none.le he)

theorem fixed_slack {e : ℝ} (he : 1/10000 ≤ e) : 4 ≤ (N:ℝ)^e := by
  apply le_trans _ (h.slack he)
  linarith [h.den16,h.den_le]

theorem grid_min {e : ℝ} (he : 1/10000 ≤ e) : ((2 ^ mesh k : ℕ):ℝ) ≤ (N:ℝ)^e := by
  have hm : ((2 ^ mesh k : ℕ):ℝ) ≤ 8 * (denom k : ℝ) := by exact_mod_cast mesh_le k
  exact hm.trans ((show 8 * (denom k : ℝ) ≤ 16 * R k ^ 6 by
    linarith [h.den_le,h.den16]).trans (h.slack he))

theorem height_pow {a : ℝ} (ha : a ≤ 1) :
    height k ^ a ≤ 2 * (N:ℝ)^a := by
  have ht : 1 ≤ height k / N := (one_le_div h.npos).mpr h.height_ge
  have hl : height k / N ≤ 2 := (div_le_iff₀ h.npos).mpr h.height_le
  have hm := Real.rpow_le_rpow_of_exponent_le ht ha
  rw [Real.rpow_one, Real.div_rpow (by unfold height; positivity) h.npos.le] at hm
  exact (div_le_iff₀ (Real.rpow_pos_of_pos h.npos a)).mp (hm.trans hl)

theorem size_lower {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1/10000 ≤ b-a)
    {D : ℕ} (hD : (N:ℝ)^b ≤ (D:ℝ) + 1) :
    height k ^ a ≤ (D:ℝ) := by
  have hm := mul_le_mul_of_nonneg_right (h.fixed_slack hb) (Real.rpow_nonneg h.npos.le a)
  rw [← Real.rpow_add h.npos, sub_add_cancel] at hm
  have hn : 1 ≤ (N:ℝ)^a := Real.one_le_rpow h.none.le ha
  linarith [h.height_pow ha']

theorem gap_lower : (N:ℝ)^(19/100:ℝ) < (N:ℝ) / denom k := by
  apply (lt_div_iff₀ h.dpos).mpr
  have hu : (denom k:ℝ) ≤ (N:ℝ)^(1/10000:ℝ) := by
    linarith [h.room,h.den_le,h.den16]
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg h.npos.le _)).trans_lt ?_
  rw [← Real.rpow_add h.npos]
  exact (Real.rpow_lt_rpow_of_exponent_lt h.none (by norm_num : 19/100 + 1/10000 < (1:ℝ))).trans_eq
    (Real.rpow_one _)

end Good
end ChenMass.Bins
end
