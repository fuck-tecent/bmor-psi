import Mathlib

theorem Conjectures.Goldbach.OaiStepLogDen : (by
  classical
  exact
    ∀ c R : ℝ, 1 < c → 1 < Real.log c / Real.log R → 0 < Real.log R) := by
  intro c R hc h
  by_contra! hR
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (Real.log_pos hc).le hR))
    (lt_trans zero_lt_one h)
