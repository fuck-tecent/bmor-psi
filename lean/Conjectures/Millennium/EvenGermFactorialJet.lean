import Mathlib
import Conjectures.Millennium.EvenGermFactorialJet.EvenSmoothDescent

theorem Conjectures.Millennium.EvenGermFactorialJet : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ r : ℝ, 0 < r → ∀ f : ℝ → E,
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f (Set.Ioo (-r) r) →
      (∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) →
    ∀ n : ℕ, iteratedDerivWithin n (fun X => f (Real.sqrt X)) (Set.Ici 0) 0 =
      ((n.factorial:ℝ) / ((2*n).factorial:ℝ)) • iteratedDeriv (2*n) f 0
) := by
  classical
  intro E _ _ _ r hr f hf he n
  change iteratedDerivWithin n (NavierStokes.EvenSmoothDescent.descent f) (Set.Ici 0) 0 =
    ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) • iteratedDeriv (2 * n) f 0
  exact NavierStokes.EvenSmoothDescent.iteratedDerivWithin_descent_zero_local hr hf he n
