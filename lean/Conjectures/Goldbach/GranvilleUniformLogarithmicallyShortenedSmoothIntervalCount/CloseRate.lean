import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.CloseMass

namespace Slim
open Filter

theorem near_budget {C ρ ε : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ Z : ℕ in atTop, 1 ≤ Z ∧ 1 ≤ Real.log (Z:ℝ) ∧
      C * (1 + Real.log (1 + 2 * Real.log Z)) + 1 ≤ ρ * (Real.log (Z:ℝ)) ^ ε := by
  have ht : Tendsto (fun Z : ℕ => Real.log (Z:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_atTop hε).def
    (show 0 < ρ / (4 * C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually hs] with Z hZ hz hll h
  refine ⟨hZ, hz, ?_⟩
  change 1 ≤ Real.log (Real.log Z) at hll
  have hp : 0 < Real.log Z := zero_lt_one.trans_le hz
  change ‖Real.log (Real.log Z)‖ ≤ ρ / (4 * C + 1) * ‖Real.log (Z:ℝ) ^ ε‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hz),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h
  have hlog := Real.log_le_log (show 0 < 1 + 2 * Real.log Z by positivity)
    (show 1 + 2 * Real.log Z ≤ 3 * Real.log Z by linarith only [hz])
  rw [Real.log_mul (by norm_num) hp.ne'] at hlog
  apply le_trans _ h
  have hm : 1 + Real.log (1 + 2 * Real.log Z) ≤ 4 * Real.log (Real.log Z) := by
    linarith only [hlog, hll, Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hm hC.le, hll]

theorem close_rate {s Z : ℕ} {ε : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hz : 1 ≤ Real.log (Z:ℝ))
    (ho : (ArithmeticFunction.cardFactors s : ℝ) ≤ (1 + ε) * Real.log (Real.log Z))
    (hm : mass s ≤ (Real.log (Z:ℝ)) ^ ε) :
    (closeCount s : ℝ) ≤ (Real.log (Z:ℝ)) ^ (Real.log 2 + 2 * ε) := by
  have hp : 0 < Real.log Z := zero_lt_one.trans_le hz
  have hb : (2:ℝ) ^ ArithmeticFunction.cardFactors s ≤
      (Real.log (Z:ℝ)) ^ (Real.log 2 + ε) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hp _),
      Real.log_pow, Real.log_rpow hp]
    have hh : (1 + ε) * Real.log 2 ≤ Real.log 2 + ε := by
      linarith only [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
        linarith only [Real.log_two_lt_d9]) hε.le]
    linarith only [mul_le_mul_of_nonneg_right ho (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_right hh (Real.log_nonneg hz)]
  rw [show Real.log 2 + 2 * ε = Real.log 2 + ε + ε by ring, Real.rpow_add hp]
  exact (close_le hs).trans (mul_le_mul hb hm (mass_nonneg s) (by positivity))

end Slim
