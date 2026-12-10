import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.FourierDiscrepancy

/- Original goldbach-frontier authors and contributors; Apache-2.0.
Comparison of the two finite von Mangoldt sums, followed by the quantitative
prime-power estimate from FourierDiscrepancy. -/
namespace Goldbach.GlobalDeviation

open Finset
open GoldbachDensityTransfer

noncomputable section

theorem mangoldtConvolution_eq (n : ℕ) :
    mangoldtConvolution n = Goldbach.goldbachR n := by
  unfold mangoldtConvolution Goldbach.goldbachR
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro k hk hnot
    have hk' := Finset.mem_range.mp hk
    have he : k = 0 ∨ k = n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      omega
    rcases he with rfl | rfl <;> simp

theorem primeWeight_eq (n : ℕ) : KcDeviation.primeWeight n = primeWeight n := rfl

theorem primeConvolution_eq (n : ℕ) : KcDeviation.goldbachR n = Rprime n := rfl

set_option maxHeartbeats 4000000 in
theorem prime_power_error {N : ℝ} (hN : 4 ≤ N) {n : ℕ}
    (hnlo : N ≤ (n : ℝ)) (hnle : (n : ℝ) ≤ 2 * N) :
    |Goldbach.goldbachR n - Rprime n| ≤ 400000 * N ^ (11 / 16 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hnr : 0 < (n : ℝ) := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hnr
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  have hconv := KcDeviation.prime_power_conv_error n hn2
  have hsqrt_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * N ^ (1 / 2 : ℝ) := by
    have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hnr.le]
      rw [sq]; exact_mod_cast Nat.sqrt_le n
    have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hnle
    have h3 : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsqN : 2 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
    push_cast
    rw [← Real.sqrt_eq_rpow]
    nlinarith
  have hlogn_le : Real.log (n : ℝ) ≤ 32 * N ^ (1 / 16 : ℝ) := by
    have h1 : Real.log (n : ℝ) = 16 * Real.log ((n : ℝ) ^ (1 / 16 : ℝ)) := by
      rw [Real.log_rpow hnr]; ring
    have h2 : Real.log ((n : ℝ) ^ (1 / 16 : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnr _)).trans (by linarith)
    have h3 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * N ^ (1 / 16 : ℝ) := by
      calc (n : ℝ) ^ (1 / 16 : ℝ)
          ≤ (2 * N) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hnr.le hnle (by norm_num)
        _ = (2 : ℝ) ^ (1 / 16 : ℝ) * N ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
        _ ≤ 2 * N ^ (1 / 16 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
            calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    linarith
  have hlog2_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
    have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    push_cast
    nlinarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ 32768 * N ^ (3 / 16 : ℝ) := by
    calc (Real.log (n : ℝ)) ^ 3
        ≤ (32 * N ^ (1 / 16 : ℝ)) ^ 3 := pow_le_pow_left₀ hlogn_nonneg hlogn_le 3
      _ = 32768 * (N ^ (1 / 16 : ℝ)) ^ 3 := by ring
      _ = 32768 * N ^ (3 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hcomb : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      400000 * N ^ (11 / 16 : ℝ) := by
    have hstep1 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        2 * (2 * N ^ (1 / 2 : ℝ)) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
      have ha : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (2 * N ^ (1 / 2 : ℝ)) := by linarith
      have hb := mul_le_mul ha hlog2_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    have hstep2 : 2 * (2 * N ^ (1 / 2 : ℝ)) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 =
        12 * N ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
    have hstep3 : 12 * N ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤
        12 * N ^ (1 / 2 : ℝ) * (32768 * N ^ (3 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    have hstep4 : 12 * N ^ (1 / 2 : ℝ) * (32768 * N ^ (3 / 16 : ℝ)) = 393216 * N ^ (11 / 16 : ℝ) := by
      have : N ^ (1 / 2 : ℝ) * N ^ (3 / 16 : ℝ) = N ^ (11 / 16 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      linarith
    linarith [Real.rpow_nonneg hN0.le (11 / 16 : ℝ)]

  rw [mangoldtConvolution_eq, primeConvolution_eq] at hconv
  exact hconv.trans hcomb

end
end Goldbach.GlobalDeviation
