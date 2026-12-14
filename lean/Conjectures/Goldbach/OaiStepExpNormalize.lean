import Mathlib

theorem Conjectures.Goldbach.OaiStepExpNormalize : (by
  classical
  exact
    ∀ t : ℝ, Real.exp 1 ^ t = Real.exp t) := by
  exact Real.exp_one_rpow
