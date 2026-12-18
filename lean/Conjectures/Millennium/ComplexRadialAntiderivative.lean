import Mathlib
import Conjectures.Millennium.ComplexRadialAntiderivative.AnalyticPrimitive

theorem Conjectures.Millennium.ComplexRadialAntiderivative : (
by
  classical
  exact
    ∀ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U → Convex ℝ U → (0 : ℂ) ∈ U → DifferentiableOn ℂ g U →
    let P : ℂ → ℂ := fun z => z * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)
    ∀ z ∈ U, HasDerivAt P (g z) z
) := by
  classical
  intro U g ho hU h0 hg P z hz
  change HasDerivAt (NavierStokes.AnalyticPrimitive.primitive g) (g z) z
  exact NavierStokes.AnalyticPrimitive.hasDerivAt_primitive ho hU h0 hg hz
