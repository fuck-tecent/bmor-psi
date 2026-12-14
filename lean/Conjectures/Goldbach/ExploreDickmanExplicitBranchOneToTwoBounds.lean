import Mathlib

theorem Conjectures.Goldbach.ExploreDickmanExplicitBranchOneToTwoBounds : (letI := Classical.propDecidable;
∀ u : ℝ, 1 ≤ u → u ≤ 2 → (2 - u ≤ 1 - Real.log u ∧ 1 - Real.log u ≤ 1 / u) ∧ (∀ v : ℝ, 1 ≤ v → v ^ (-v) ≤ Real.exp (-(v - 1)))) := by
  intro u hu1 hu2
  have hu0 : 0 < u := by linarith
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h2 : 1 - u⁻¹ ≤ Real.log u := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at h
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith
  · rw [one_div]
    linarith
  · intro v hv1
    have hv0 : 0 < v := by linarith
    have hlogv : 1 - v⁻¹ ≤ Real.log v := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv0)
      rw [Real.log_inv] at h
      linarith
    have hmul : v - 1 ≤ v * Real.log v := by
      have h := mul_le_mul_of_nonneg_left hlogv (le_of_lt hv0)
      have hveq : v * (1 - v⁻¹) = v - 1 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ (ne_of_gt hv0)]
      rw [hveq] at h
      exact h
    rw [Real.rpow_def_of_pos hv0]
    rw [show Real.log v * (-v) = -(v * Real.log v) by ring]
    exact Real.exp_le_exp.mpr (by linarith)
