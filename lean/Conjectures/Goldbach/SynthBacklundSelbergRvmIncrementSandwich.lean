import Mathlib

theorem Conjectures.Goldbach.SynthBacklundSelbergRvmIncrementSandwich : (letI := Classical.propDecidable;
∀ (T H E_S B_S N_diff : ℝ), 2 * Real.pi ≤ T → 0 ≤ H → |E_S| ≤ B_S → let M : ℝ → ℝ := fun t => (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)); N_diff = M (T + H) - M T + E_S → ((H / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) ≤ M (T + H) - M T ∧ M (T + H) - M T ≤ (H / (2 * Real.pi)) * Real.log ((T + H) / (2 * Real.pi))) ∧ ((H / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - B_S ≤ N_diff ∧ N_diff ≤ (H / (2 * Real.pi)) * Real.log ((T + H) / (2 * Real.pi)) + B_S)) := by
  intro T H E_S B_S N_diff hT hH hE
  intro Mlet hND
  set a := T / (2 * Real.pi) with ha_def
  set b := H / (2 * Real.pi) with hb_def
  have hpi : 0 < Real.pi := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have ha : 0 < a := by rw [ha_def]; positivity
  have hb : 0 ≤ b := by rw [hb_def]; positivity
  have hTeq : T = 2 * Real.pi * a := by rw [ha_def]; field_simp
  have hHeq : H = 2 * Real.pi * b := by rw [hb_def]; field_simp
  have hab : 0 < a + b := by linarith
  have hlog_le : Real.log (1 + b / a) ≤ b / a := by
    have h1 : (0 : ℝ) < 1 + b / a := by positivity
    have h2 := Real.log_le_sub_one_of_pos h1
    linarith
  have hlog_ge : (b / a) / (1 + b / a) ≤ Real.log (1 + b / a) := by
    have h1 : (0 : ℝ) < 1 + b / a := by positivity
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : 1 - (1 + b / a)⁻¹ = (b / a) / (1 + b / a) := by
      field_simp
      ring
    linarith
  have hlog_split : Real.log (a + b) = Real.log a + Real.log (1 + b / a) := by
    have h1 : a + b = a * (1 + b / a) := by
      field_simp
    rw [h1, Real.log_mul (ne_of_gt ha) (by positivity)]
  have hM : Mlet (T + H) - Mlet T
      = b * Real.log (a + b) + a * Real.log (1 + b / a) - b := by
    dsimp only [Mlet]
    have e1 : T + H = 2 * Real.pi * (a + b) := by rw [hTeq, hHeq]; ring
    conv_lhs => rw [e1, hTeq]
    have s1 : (2 * Real.pi * (a + b)) / (2 * Real.pi) = a + b := by field_simp
    have s2 : (2 * Real.pi * (a + b)) / (2 * Real.pi * Real.exp 1) = (a + b) / Real.exp 1 := by
      field_simp
    have s3 : (2 * Real.pi * a) / (2 * Real.pi) = a := by field_simp
    have s4 : (2 * Real.pi * a) / (2 * Real.pi * Real.exp 1) = a / Real.exp 1 := by
      field_simp
    rw [s1, s2, s3, s4]
    have l1 : Real.log ((a + b) / Real.exp 1) = Real.log (a + b) - 1 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
    have l2 : Real.log (a / Real.exp 1) = Real.log a - 1 := by
      rw [Real.log_div (ne_of_gt ha) (by positivity), Real.log_exp]
    rw [l1, l2, hlog_split]
    ring
  have hupper : Mlet (T + H) - Mlet T ≤ b * Real.log (a + b) := by
    rw [hM]
    have hmul : a * Real.log (1 + b / a) ≤ a * (b / a) :=
      mul_le_mul_of_nonneg_left hlog_le (le_of_lt ha)
    have hsimp : a * (b / a) = b := by field_simp
    linarith
  have hlower : b * Real.log a ≤ Mlet (T + H) - Mlet T := by
    rw [hM, hlog_split]
    have hu : (b / a) / (1 + b / a) = b / (a + b) := by
      field_simp
    rw [hu] at hlog_ge
    have hmul : (a + b) * (b / (a + b)) ≤ (a + b) * Real.log (1 + b / a) :=
      mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hab)
    have hsimp : (a + b) * (b / (a + b)) = b := by field_simp
    nlinarith
  have hE1 : -B_S ≤ E_S := (abs_le.mp hE).1
  have hE2 : E_S ≤ B_S := (abs_le.mp hE).2
  have hAb : (T + H) / (2 * Real.pi) = a + b := by
    have e1 : T + H = 2 * Real.pi * (a + b) := by rw [hTeq, hHeq]; ring
    rw [e1]
    field_simp
  rw [hAb]
  constructor
  · exact ⟨hlower, hupper⟩
  · constructor
    · rw [hND]; linarith
    · rw [hND]; linarith
