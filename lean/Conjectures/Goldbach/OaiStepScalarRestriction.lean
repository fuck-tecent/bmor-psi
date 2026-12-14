import Mathlib

theorem Conjectures.Goldbach.OaiStepScalarRestriction : (by
  classical
  exact
    ∀ z : Fin 2 → ℂ, AlgebraicIndependent (algebraicClosure ℚ ℂ) z → AlgebraicIndependent ℚ z) := by
  intro z hz
  exact hz.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
