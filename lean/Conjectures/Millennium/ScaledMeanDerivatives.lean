import Mathlib
import Conjectures.Millennium.ScaledMeanDerivatives.EvenSmoothDescent

theorem Conjectures.Millennium.ScaledMeanDerivatives : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ f : ℝ → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → ∀ n : ℕ, ∀ x : ℝ,
      iteratedDeriv n (fun y => ∫ t in (0:ℝ)..1, f (t*y)) x =
        ∫ t in (0:ℝ)..1, t^n • iteratedDeriv n f (t*x)
) := by
  classical
  intro E _ _ f hf n x
  change iteratedDeriv n (NavierStokes.EvenSmoothDescent.average f) x = _
  exact NavierStokes.EvenSmoothDescent.iteratedDeriv_average hf n x
