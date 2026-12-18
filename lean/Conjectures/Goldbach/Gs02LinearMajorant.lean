import Mathlib

theorem Conjectures.Goldbach.Gs02LinearMajorant : (by
  classical
  exact
    ∀ x : ℝ, 0 < x → Real.tanh x < x) := by
  intro x hx
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun y _ => Real.hasDerivAt_sinh y)
  rw [Real.sinh_zero, sub_zero, sub_zero] at h
  have hlt : Real.cosh c < Real.cosh x := by
    rw [Real.cosh_lt_cosh, abs_of_pos hc.1, abs_of_pos hx]
    exact hc.2
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x), mul_comm]
  exact (div_lt_iff₀ hx).mp (h ▸ hlt : Real.sinh x / x < Real.cosh x)
