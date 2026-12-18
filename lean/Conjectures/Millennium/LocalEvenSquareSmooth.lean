import Mathlib
import Conjectures.Millennium.LocalEvenSquareSmooth.EvenSmoothDescent

theorem Conjectures.Millennium.LocalEvenSquareSmooth : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ r : ℝ, 0 < r → ∀ f : ℝ → E,
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f (Set.Ioo (-r) r) →
      (∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) →
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun X => f (Real.sqrt X)) (Set.Ico 0 (r^2))
) := by
  classical
  intro E _ _ _ r hr f hf he
  change ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (NavierStokes.EvenSmoothDescent.descent f) (Set.Ico 0 (r ^ 2))
  exact NavierStokes.EvenSmoothDescent.contDiffOn_descent_local hr hf he
