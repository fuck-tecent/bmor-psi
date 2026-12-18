import Mathlib

theorem Conjectures.Goldbach.Gs02TanhRange : (by
  classical
  exact
    ∀ x : ℝ, |Real.tanh x| < 1 ∧ (1-|Real.tanh x|)*(1+|Real.tanh x|)*(Real.cosh x)^2 = 1) := by
  intro x
  refine ⟨Real.abs_tanh_lt_one x, ?_⟩
  rw [show (1 - |Real.tanh x|) * (1 + |Real.tanh x|) = 1 - |Real.tanh x| ^ 2 by ring,
    sq_abs, Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (Real.cosh_pos x).ne')]
  exact Real.cosh_sq_sub_sinh_sq x
