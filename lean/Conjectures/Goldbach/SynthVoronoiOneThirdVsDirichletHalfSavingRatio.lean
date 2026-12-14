import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthVoronoiOneThirdVsDirichletHalfSavingRatio : (letI := Classical.propDecidable;
(((1 : ℝ) / 2 - 1 / 3) / ((1 : ℝ) / 2 - 1 / 4) = 2 / 3) ∧ (∀ (C_V C_D X : ℝ), 0 < C_V → 0 < C_D → 2 ≤ X → (12 * C_V / C_D) ^ (12 : ℕ) < X → C_V * X ^ ((1 : ℝ) / 3) * Real.log X < C_D * X ^ ((1 : ℝ) / 2))) := by
  change (((1 : ℝ) / 2 - 1 / 3) / ((1 : ℝ) / 2 - 1 / 4) = 2 / 3) ∧ _
  constructor
  · norm_num
  intro C_V C_D X hV hD hX hthreshold
  have hx : 0 < X := by linarith
  have hbase : 0 < 12 * C_V / C_D := div_pos (mul_pos (by norm_num) hV) hD
  have hroot : 12 * C_V / C_D < X ^ ((1 : ℝ) / 12) := by
    have hr := Real.rpow_lt_rpow (pow_nonneg hbase.le 12) hthreshold
      (show 0 < (1 : ℝ) / 12 by norm_num)
    rw [← Real.rpow_natCast (12 * C_V / C_D) 12,
      ← Real.rpow_mul hbase.le] at hr
    norm_num at hr
    exact hr
  have hcv : 12 * C_V < C_D * X ^ ((1 : ℝ) / 12) := by
    simpa [mul_comm] using (div_lt_iff₀ hD).mp hroot
  have hlog : Real.log X ≤ 12 * X ^ ((1 : ℝ) / 12) := by
    have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 12))
    rw [Real.log_rpow hx] at hb
    linarith
  have hpow : X ^ ((1 : ℝ) / 3) ≤ X ^ ((5 : ℝ) / 12) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hfactor :
      X ^ ((1 : ℝ) / 12) * X ^ ((5 : ℝ) / 12) = X ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hx]
    norm_num
  calc
    C_V * X ^ ((1 : ℝ) / 3) * Real.log X
        ≤ C_V * X ^ ((1 : ℝ) / 3) * (12 * X ^ ((1 : ℝ) / 12)) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hV.le (Real.rpow_nonneg hx.le _))
    _ = (12 * C_V) * X ^ ((1 : ℝ) / 12) * X ^ ((1 : ℝ) / 3) := by ring
    _ < (C_D * X ^ ((1 : ℝ) / 12)) * X ^ ((1 : ℝ) / 12) * X ^ ((1 : ℝ) / 3) :=
      mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hcv (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hx _)
    _ = C_D * (X ^ ((1 : ℝ) / 12) * (X ^ ((1 : ℝ) / 12) * X ^ ((1 : ℝ) / 3))) := by ring
    _ = C_D * X ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num
