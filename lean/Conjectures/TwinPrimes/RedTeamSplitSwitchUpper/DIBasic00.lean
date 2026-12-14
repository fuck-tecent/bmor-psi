import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ThresholdBounds
section
namespace Erdos287

set_option maxHeartbeats 2600000 in
theorem sieveDimension_pos : 0 < sieveDimension := by
  have := sieveDimension_ge_26
  omega

set_option maxHeartbeats 2600000 in
theorem threshold_exponent_ge_1024 : 1024 ≤ 1024 * sieveDimension ^ 8 := by
  have hpow : 1 ≤ sieveDimension ^ 8 := Nat.succ_le_of_lt (pow_pos sieveDimension_pos 8)
  omega

set_option maxHeartbeats 2600000 in
private theorem two_pow_le_thresholdForDimension (k e : ℕ)
    (he : e ≤ 2 ^ (1024 * k ^ 8)) : 2 ^ e ≤ thresholdForDimension k := by
  unfold thresholdForDimension
  exact Nat.pow_le_pow_right (n := 2) (by decide) he

set_option maxHeartbeats 2600000 in
private theorem thresholdForDimension_ge_100000 (k : ℕ) (hk : 0 < k) :
    100000 ≤ thresholdForDimension k := by
  have hpow : 1 ≤ k ^ 8 := Nat.succ_le_of_lt (pow_pos hk 8)
  have hinner : 17 ≤ 2 ^ (1024 * k ^ 8) := by
    calc
      17 ≤ 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  exact (show 100000 ≤ 2 ^ 17 by norm_num).trans
    (two_pow_le_thresholdForDimension k 17 hinner)

set_option maxHeartbeats 2600000 in
theorem M26_ge_100000 : 100000 ≤ M26 := by
  unfold M26
  exact thresholdForDimension_ge_100000 sieveDimension sieveDimension_pos

set_option maxHeartbeats 2600000 in
theorem M26_pos : 0 < M26 := by
  have := M26_ge_100000
  omega

set_option maxHeartbeats 2600000 in
theorem M26_cast_pos : (0 : ℝ) < M26 := by exact_mod_cast M26_pos

set_option maxHeartbeats 2600000 in
private theorem log_thresholdForDimension (k : ℕ) :
    Real.log (thresholdForDimension k : ℝ) = (2 : ℝ) ^ (1024 * k ^ 8) * Real.log 2 := by
  unfold thresholdForDimension
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

set_option maxHeartbeats 2600000 in
theorem log_M26 : Real.log (M26 : ℝ) =
    (2 : ℝ) ^ (1024 * sieveDimension ^ 8) * Real.log 2 := by
  unfold M26
  exact log_thresholdForDimension sieveDimension

set_option maxHeartbeats 2600000 in
theorem pos_of_M26_quarter_le {t : ℝ} (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    0 < t :=
  (Real.rpow_pos_of_pos M26_cast_pos _).trans_le ht

set_option maxHeartbeats 2600000 in
theorem log_lower_bound_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (1024 * sieveDimension ^ 8) * Real.log 2 / 4 ≤ Real.log t := by
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos M26_cast_pos _) ht
  rw [Real.log_rpow M26_cast_pos, log_M26] at hlog
  linarith

set_option maxHeartbeats 2600000 in
theorem two_pow_le_log_of_M26_quarter_le {e : ℕ} {t : ℝ}
    (he : e + 3 ≤ 1024 * sieveDimension ^ 8)
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ e ≤ Real.log t := by
  have hlog := log_lower_bound_of_M26_quarter_le ht
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (1024 * sieveDimension ^ 8) := by positivity
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogsmall : (2 : ℝ) ^ (1024 * sieveDimension ^ 8) / 8 ≤ Real.log t := by
    have hprod := mul_nonneg hpow (sub_nonneg.mpr hlogtwo)
    generalize (2 : ℝ) ^ (1024 * sieveDimension ^ 8) = P at hlog hprod ⊢
    nlinarith only [hlog, hprod]
  have hepow : (2 : ℝ) ^ (e + 3) ≤ (2 : ℝ) ^ (1024 * sieveDimension ^ 8) :=
    pow_le_pow_right₀ (by norm_num) he
  rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num] at hepow
  linarith

set_option maxHeartbeats 2600000 in
theorem one_le_log_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) : 1 ≤ Real.log t := by
  have h := two_pow_le_log_of_M26_quarter_le (e := 0)
    (by have := threshold_exponent_ge_1024; omega) ht
  simpa only [pow_zero] using h

end Erdos287
end

-- Adapted from Erdos287.DIThreshold
section
namespace Erdos287.DIThreshold

set_option maxHeartbeats 2600000 in
theorem cutoff_constant_le_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {j : ℕ} (hj : j ≤ 10 ^ 20) :
    (10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j ≤ X := by
  have hX0 := pos_of_M26_quarter_le hX
  have hv := two_pow_le_log_of_M26_quarter_le (e := 200)
    (by have := threshold_exponent_ge_1024; omega) hX
  have hlarge : (10 : ℝ) ^ 45 ≤ Real.log X := (by norm_num : (10 : ℝ) ^ 45 ≤ 2 ^ 200).trans hv
  have hjR : (j : ℝ) ≤ (10 : ℝ) ^ 20 := by exact_mod_cast hj
  have hbase : (0 : ℝ) < 16 * ((j : ℝ) + 1) := by positivity
  have hbasele : 16 * ((j : ℝ) + 1) ≤ 16 * ((10 : ℝ) ^ 20 + 1) := by linarith
  have hm := mul_le_mul hjR hbasele hbase.le (by positivity : (0 : ℝ) ≤ 10 ^ 20)
  have hlog : Real.log ((10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j) ≤ (10 : ℝ) ^ 45 := by
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hbase.ne'), Real.log_pow]
    have h₁ : Real.log ((10 : ℝ) ^ 5) ≤ (10 : ℝ) ^ 5 := Real.log_le_self (by positivity)
    rw [Real.log_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_self hbase.le) (Nat.cast_nonneg j)
    norm_num at h₁ hm ⊢
    linarith only [h₁, h₂, hm]
  exact (Real.log_le_log_iff (by positivity) hX0).mp (hlog.trans hlarge)

end Erdos287.DIThreshold
end
