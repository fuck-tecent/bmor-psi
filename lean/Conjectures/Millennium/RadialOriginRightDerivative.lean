import Mathlib
import Conjectures.Millennium.RadialOriginRightDerivative.EvenSmoothDescent

theorem Conjectures.Millennium.RadialOriginRightDerivative : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ f : ℝ → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → Function.Even f →
    let R := fun (g : ℝ → E) (y : ℝ) => (1/2:ℝ) • (∫ t in (0:ℝ)..1, iteratedDeriv 2 g (t*y))
    HasDerivWithinAt (fun X => f (Real.sqrt X)) (R f 0) (Set.Ici 0) 0
) := by
  classical
  intro E _ _ _ f hf he
  change HasDerivWithinAt (NavierStokes.EvenSmoothDescent.descent f) (NavierStokes.EvenSmoothDescent.radialDerivative f 0) (Set.Ici 0) 0
  exact NavierStokes.EvenSmoothDescent.hasDerivWithinAt_descent_zero hf he
