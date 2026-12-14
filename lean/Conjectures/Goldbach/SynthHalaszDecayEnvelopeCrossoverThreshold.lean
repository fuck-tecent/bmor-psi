import Mathlib

theorem Conjectures.Goldbach.SynthHalaszDecayEnvelopeCrossoverThreshold : (letI := Classical.propDecidable;
∀ (M ε : ℝ), 0 ≤ M → 0 < ε → ε < 1 → ((1 + M) * Real.exp (-M) ≤ 1 ∧ (1 + M) * Real.exp (-M) ≤ 2 * Real.exp (-M / 2)) ∧ (2 * Real.log (2 / ε) ≤ M → (1 + M) * Real.exp (-M) ≤ ε)) := by
  intro M ε hM hε hε1
  have gen : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-x) ≤ 1 := by
    intro x hx
    have hxe : x ≤ Real.exp x := by
      have h := Real.add_one_le_exp (x - 1)
      have h2 : Real.exp (x - 1) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    nlinarith
  have h1 : (1 + M) * Real.exp (-M) ≤ 1 := by
    have h := Real.add_one_le_exp M
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos M)]
    nlinarith
  have h1' : (1 + M / 2) * Real.exp (-(M / 2)) ≤ 1 := by
    have h := Real.add_one_le_exp (M / 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (M / 2))]
    nlinarith
  have hA : (1 + M) * Real.exp (-(M / 2)) ≤ 2 := by
    have hM2 := gen (M / 2) (by linarith)
    have hs : (1 + M) * Real.exp (-(M / 2))
        = (1 + M / 2) * Real.exp (-(M / 2)) + (M / 2) * Real.exp (-(M / 2)) := by ring
    linarith
  have e : Real.exp (-M) = Real.exp (-(M / 2)) * Real.exp (-(M / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : (1 + M) * Real.exp (-M) ≤ 2 * Real.exp (-(M / 2)) := by
    rw [e]
    calc (1 + M) * (Real.exp (-(M / 2)) * Real.exp (-(M / 2)))
        = ((1 + M) * Real.exp (-(M / 2))) * Real.exp (-(M / 2)) := by ring
      _ ≤ 2 * Real.exp (-(M / 2)) := mul_le_mul_of_nonneg_right hA (Real.exp_pos (-(M / 2))).le
  constructor
  · refine ⟨h1, ?_⟩
    rw [neg_div]
    exact h2
  · intro hM3
    have h6 : Real.exp (-(Real.log (2 / ε))) = ε / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 / ε), inv_div]
    have h5 : Real.exp (-(M / 2)) ≤ ε / 2 := by
      have h5' : Real.exp (-(M / 2)) ≤ Real.exp (-(Real.log (2 / ε))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [h6] at h5'
      exact h5'
    calc (1 + M) * Real.exp (-M) ≤ 2 * Real.exp (-(M / 2)) := h2
      _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ ≤ ε := by linarith
