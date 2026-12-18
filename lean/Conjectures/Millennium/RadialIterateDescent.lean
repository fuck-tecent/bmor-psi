import Mathlib
import Conjectures.Millennium.RadialIterateDescent.EvenSmoothDescent

theorem Conjectures.Millennium.RadialIterateDescent : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ f : ℝ → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → Function.Even f →
    let R := fun (g : ℝ → E) (y : ℝ) => (1/2:ℝ) • (∫ t in (0:ℝ)..1, iteratedDeriv 2 g (t*y))
    ∀ n : ℕ, Set.EqOn (iteratedDerivWithin n (fun X => f (Real.sqrt X)) (Set.Ici 0))
      (fun X => ((R^[n]) f) (Real.sqrt X)) (Set.Ici 0)
) := by
  classical
  intro E _ _ _ f hf he R n
  change Set.EqOn (iteratedDerivWithin n (NavierStokes.EvenSmoothDescent.descent f) (Set.Ici 0))
    (NavierStokes.EvenSmoothDescent.descent (NavierStokes.EvenSmoothDescent.radialIterate f n)) (Set.Ici 0)
  exact NavierStokes.EvenSmoothDescent.iteratedDerivWithin_descent hf he n
