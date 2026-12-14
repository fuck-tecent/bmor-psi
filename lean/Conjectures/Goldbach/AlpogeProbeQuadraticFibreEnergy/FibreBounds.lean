import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

noncomputable section
namespace ProbeSieve

theorem fibre_bounds {N P M E L : ℝ} (hL : 20000 ≤ L) (hm : 0 ≤ M)
    (hp : P * L^6 ≤ 10 * N^2 * L * L ^ (1/4:ℝ))
    (h : M * L^2 ≤ N * L ^ (1/4:ℝ))
    (he : E ≤ 128*P + 64*M^2) : E * L^3 ≤ N^2 := by
  have hl : 0 < L := by linarith
  have ht : L ^ (1/4:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith) (show (1/4:ℝ) ≤ 1 by norm_num)
  have hp' : 256 * P * L^3 ≤ N^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 3)
    linarith only [hp, mul_le_mul_of_nonneg_left ht (show 0 ≤ 10 * N^2 * L by positivity),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ N^2 * L^2 by positivity),
      show 0 ≤ N^2 * L^2 by positivity]
  have hm' : 128 * M^2 * L^3 ≤ N^2 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg hm (sq_nonneg _)) h 2
    have hs : (L ^ (1/4:ℝ)) ^ 2 = Real.sqrt L := by
      rw [← Real.rpow_mul_natCast hl.le, Real.sqrt_eq_rpow]
      norm_num
    rw [mul_pow, mul_pow, hs] at h2
    have hu : 128 * Real.sqrt L ≤ L := by
      nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg L]
    apply le_of_mul_le_mul_right _ hl
    linarith only [h2, mul_le_mul_of_nonneg_left hu (sq_nonneg N)]
  linarith only [hp', hm', mul_le_mul_of_nonneg_right he (pow_nonneg hl.le 3)]

end ProbeSieve
