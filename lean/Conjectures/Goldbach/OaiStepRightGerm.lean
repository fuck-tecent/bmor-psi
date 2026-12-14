import Mathlib

theorem Conjectures.Goldbach.OaiStepRightGerm : (by
  classical
  exact
    ∀ᶠ z : ℂ in nhds (2 : ℂ), 1 < z.re) := by
  filter_upwards [Metric.ball_mem_nhds (2 : ℂ) one_pos] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h := Complex.abs_re_le_norm (z - 2)
  rw [Complex.sub_re] at h
  simp at h
  have : |z.re - 2| < 1 := lt_of_le_of_lt h hz
  linarith [(abs_lt.mp this).1]
