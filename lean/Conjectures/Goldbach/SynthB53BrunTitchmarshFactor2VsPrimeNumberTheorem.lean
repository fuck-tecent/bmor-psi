import Mathlib

theorem Conjectures.Goldbach.SynthB53BrunTitchmarshFactor2VsPrimeNumberTheorem : (letI := Classical.propDecidable;
∀ (x alpha phi_q : ℝ),
  1 < x → 0 < alpha → alpha < 1 → 0 < phi_q →
  let q : ℝ := x ^ alpha
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let M : ℝ := x / (phi_q * Real.log x)
  (BT / M = 2 / (1 - alpha)) ∧
  (2 < BT / M) ∧
  (alpha = 1 / 2 → BT / M = 4)) := by
  intro x alpha phi_q hx ha ha₁ hp q BT M
  have hx₀ : 0 < x := lt_trans zero_lt_one hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hd : 0 < 1 - alpha := sub_pos.mpr ha₁
  have hlog : Real.log (x / q) = (1 - alpha) * Real.log x := by
    show Real.log (x / x ^ alpha) = (1 - alpha) * Real.log x
    rw [Real.log_div hx₀.ne' (Real.rpow_pos_of_pos hx₀ alpha).ne',
      Real.log_rpow hx₀]
    ring
  have hr : BT / M = 2 / (1 - alpha) := by
    show (2 * x / (phi_q * Real.log (x / q))) /
      (x / (phi_q * Real.log x)) = 2 / (1 - alpha)
    rw [hlog]
    field_simp [hx₀.ne', hp.ne', hl.ne', hd.ne'] <;> ring
  refine ⟨hr, ?_, ?_⟩
  · rw [hr]
    apply (lt_div_iff₀ hd).2
    linarith
  · intro h
    rw [hr, h]
    norm_num
