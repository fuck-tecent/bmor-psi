import Mathlib

theorem Conjectures.Goldbach.OaiStepIndependentComponent : (by
  classical
  exact
    ∀ {ι : Type} (x : ι → ℂ), AlgebraicIndependent (algebraicClosure ℚ ℂ) x → ∀ i, Transcendental ℚ (x i)) := by
  intro ι x hx i
  have h : AlgebraicIndependent ℚ x :=
    hx.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  exact h.transcendental i
