import Mathlib

theorem Conjectures.Goldbach.OaiStepEvalNorm : (by
  classical
  exact
    ∀ (x : ℝ) (P : Polynomial ℤ), ‖Polynomial.aeval (x : ℂ) P‖ = |Polynomial.aeval x P|) := by
  intro x P
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.aeval_algebraMap_apply]
  exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
