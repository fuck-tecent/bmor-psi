import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CoarseTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge#L28-L127 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators ArithmeticFunction.Omega

theorem log2I_mem : GridI.Mem (Real.log 2) log2I := by
  unfold GridI.Mem log2I SCALE
  dsimp only
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp ((6931471805 : ℤ) / (10000000000 : ℤ) : ℝ) ≤
        (109050773266 / 100000000000 : ℝ) ^ 8 := by
      apply exp_upper_of_dyadic 8 12 (by decide) (by decide)
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
    exact h1.trans (by norm_num)
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (1090507732668 / 1000000000000 : ℝ) ^ 8 ≤
        Real.exp ((6931471806 : ℤ) / (10000000000 : ℤ) : ℝ) := by
      apply exp_lower_of_dyadic 8 12 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact le_trans (by norm_num) h2

theorem exp_3684_lt_ten_pow_1600 : Real.exp 3684 < (10 : ℝ) ^ 1600 := by
  have hbase : Real.exp (921 / 400 : ℝ) < (10 : ℝ) := by
    have hstep : Real.exp (921 / 400 : ℝ) ≤ (133351 / 100000 : ℝ) ^ 8 := by
      apply exp_upper_of_dyadic 8 10 (by decide) (by decide)
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
    exact lt_of_le_of_lt hstep (by norm_num)
  have hlog : (921 / 400 : ℝ) < Real.log 10 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hbase
  have h10 : (10 : ℝ) ^ (1600 : ℕ) = Real.exp (((1600 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change Real.exp 3684 < (10 : ℝ) ^ (1600 : ℕ)
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

theorem log_ge_3684_of_ge_1e1600 {N : ℕ} (hlo : 10 ^ 1600 ≤ N) :
    (3684 : ℝ) ≤ Real.log (N : ℝ) := by
  have hloR : (10 : ℝ) ^ 1600 ≤ (N : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hlo)
  have hpos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos 3684) (exp_3684_lt_ten_pow_1600.le.trans hloR)
  rw [Real.le_log_iff_exp_le hpos]
  exact exp_3684_lt_ten_pow_1600.le.trans hloR

theorem coarse_ten_pow_1600_lt_exp_3685 : (10 : ℝ) ^ 1600 < Real.exp 3685 := by
  have hbase : (10 : ℝ) < Real.exp (737 / 320 : ℝ) := by
    have hstep : (17785 / 10000 : ℝ) ^ 4 ≤ Real.exp (737 / 320 : ℝ) := by
      apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog : Real.log 10 < (737 / 320 : ℝ) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hbase
  have h10 : (10 : ℝ) ^ (1600 : ℕ) = Real.exp (((1600 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (1600 : ℕ) < Real.exp 3685
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

theorem ten_pow_25000_lt_exp_57600 : (10 : ℝ) ^ 25000 < Real.exp 57600 := by
  have hbase : (10 : ℝ) ^ 10 < Real.exp (576 / 25 : ℝ) := by
    have hstep : (1284 / 625 : ℝ) ^ 32 ≤ Real.exp (576 / 25 : ℝ) := by
      apply exp_lower_of_dyadic 32 10 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog10 : (10 : ℝ) * Real.log 10 < (576 / 25 : ℝ) := by
    have h1 : Real.log ((10 : ℝ) ^ 10) < (576 / 25 : ℝ) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr hbase
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have h10 : (10 : ℝ) ^ (25000 : ℕ) = Real.exp (((25000 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (25000 : ℕ) < Real.exp 57600
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

theorem log_le_57600_of_le_1e25000 {N : ℕ} (hhi : N ≤ 10 ^ 25000) :
    Real.log (N : ℝ) ≤ (57600 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos)]
    have hN : (N : ℝ) ≤ (10 : ℝ) ^ 25000 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hhi)
    exact hN.trans ten_pow_25000_lt_exp_57600.le

end BuchstabSwitchingK2.FiniteSlabs
