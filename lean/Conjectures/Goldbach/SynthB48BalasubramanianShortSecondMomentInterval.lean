import Mathlib

theorem Conjectures.Goldbach.SynthB48BalasubramanianShortSecondMomentInterval : (letI := Classical.propDecidable;
∀ (I E : ℝ → ℝ) (C_B c_gam T H eps : ℝ),
  0 < C_B → 0 ≤ c_gam → 2 * Real.pi * Real.exp 1 ≤ T → 0 < H → H ≤ T → 0 ≤ eps → eps ≤ (1 : ℝ) / 6 →
  (∀ x : ℝ, 1 ≤ x → I x = x * Real.log (x / (2 * Real.pi)) + c_gam * x + E x) →
  (∀ x : ℝ, 1 ≤ x → |E x| ≤ C_B * x ^ ((1 : ℝ) / 3 + eps)) →
  (|E (T + H) - E T| ≤ 3 * C_B * T ^ ((1 : ℝ) / 3 + eps)) ∧
  (H * (Real.log (T / (2 * Real.pi)) + c_gam) - 3 * C_B * T ^ ((1 : ℝ) / 3 + eps) ≤ I (T + H) - I T) ∧
  ((3 * C_B * T ^ ((1 : ℝ) / 3 + eps) < H * (Real.log (T / (2 * Real.pi)) + c_gam)) → 0 < I (T + H) - I T)) := by
  intro I E C_B c_gam T H eps hC hc hT hH hHT he0 he1 hI hE
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hexp : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hT1 : (6:ℝ) ≤ T := by nlinarith
  have hTpos : (0:ℝ) < T := by linarith
  have ha0 : (0:ℝ) ≤ (1:ℝ) / 3 + eps := by linarith
  have ha1 : (1:ℝ) / 3 + eps ≤ 1 := by linarith
  have hE1 := abs_le.mp (hE (T + H) (by linarith))
  have hE2 := abs_le.mp (hE T (by linarith))
  have hp1 : (T + H) ^ ((1:ℝ) / 3 + eps) ≤ (2 * T) ^ ((1:ℝ) / 3 + eps) :=
    Real.rpow_le_rpow (by linarith) (by linarith) ha0
  have hp2 : (2 * T) ^ ((1:ℝ) / 3 + eps) = (2:ℝ) ^ ((1:ℝ) / 3 + eps) * T ^ ((1:ℝ) / 3 + eps) :=
    Real.mul_rpow (by norm_num) hTpos.le
  have hp3 : (2:ℝ) ^ ((1:ℝ) / 3 + eps) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha1
    rwa [Real.rpow_one] at this
  have hTa : 0 ≤ T ^ ((1:ℝ) / 3 + eps) := Real.rpow_nonneg hTpos.le _
  have hp4 : (T + H) ^ ((1:ℝ) / 3 + eps) ≤ 2 * T ^ ((1:ℝ) / 3 + eps) := by
    rw [hp2] at hp1; nlinarith
  have hp5 : C_B * (T + H) ^ ((1:ℝ) / 3 + eps) ≤ C_B * (2 * T ^ ((1:ℝ) / 3 + eps)) :=
    mul_le_mul_of_nonneg_left hp4 hC.le
  have part1 : |E (T + H) - E T| ≤ 3 * C_B * T ^ ((1 : ℝ) / 3 + eps) := by
    rw [abs_le]; constructor <;> nlinarith [hE1.1, hE1.2, hE2.1, hE2.2]
  have hpd : (0:ℝ) < 2 * Real.pi := by positivity
  have hL : Real.log (T / (2 * Real.pi)) ≤ Real.log ((T + H) / (2 * Real.pi)) := by
    apply Real.log_le_log (div_pos hTpos hpd)
    gcongr
    linarith
  have hLm : (T + H) * Real.log (T / (2 * Real.pi)) ≤ (T + H) * Real.log ((T + H) / (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hD := abs_le.mp part1
  have part2 : H * (Real.log (T / (2 * Real.pi)) + c_gam) - 3 * C_B * T ^ ((1 : ℝ) / 3 + eps) ≤ I (T + H) - I T := by
    rw [hI (T + H) (by linarith), hI T (by linarith)]
    nlinarith [hD.1]
  refine ⟨part1, part2, ?_⟩
  intro h
  linarith
