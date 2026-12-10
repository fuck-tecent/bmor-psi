import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.WindowEstimate
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.Moment.KcDeviationMomentInequality

theorem Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2 : (by
  classical
  exact
    ∀ (γ δ : ℝ), 0 < γ → γ < 1/2 → 0 < δ → ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧ ∀ (X : ℝ) (a : ℤ) (m : ℕ), 3 ≤ X → (∀ k : ℕ, k ∈ Finset.range m → X ≤ ((a + (k : ℤ) : ℤ) : ℝ) ∧ ((a + (k : ℤ) : ℤ) : ℝ) ≤ 2 * X) → Real.log (m : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * X))) ^ (2 + δ)) → ((Finset.range m).filter (fun k : ℕ => let n := a + (k : ℤ); Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n)).card < Real.sqrt (m : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))))) := by
  intro _ δ _ _ hδ
  exact ShortIntervalExceptions.short_interval_of_moments Conjectures.Goldbach.KcDeviationMomentInequality δ hδ
