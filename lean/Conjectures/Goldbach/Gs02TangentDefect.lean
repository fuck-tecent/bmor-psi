import Mathlib

theorem Conjectures.Goldbach.Gs02TangentDefect : (by
  classical
  exact
    ∀ x : ℝ, 0 < x → x*(1-(Real.tanh x)^2) < Real.tanh x) := by
  intro x hx
  have hc := Real.cosh_pos x
  have h := Real.self_lt_sinh_iff.mpr (show 0 < 2 * x by positivity)
  rw [Real.sinh_two_mul] at h
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [h, congrArg (fun t : ℝ => x * t) (Real.cosh_sq_sub_sinh_sq x)]
