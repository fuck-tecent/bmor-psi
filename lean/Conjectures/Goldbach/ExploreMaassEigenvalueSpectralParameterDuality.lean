import Mathlib

theorem Conjectures.Goldbach.ExploreMaassEigenvalueSpectralParameterDuality : (letI := Classical.propDecidable;
∀ (θ : ℝ), 0 ≤ θ → θ ≤ ((1 : ℝ) / 2) →
  let lam : ℝ := ((1 : ℝ) / 4) - θ ^ 2;
  ((((3 : ℝ) / 16) ≤ lam) ↔ θ ≤ ((1 : ℝ) / 4)) ∧
  ((((975 : ℝ) / 4096) ≤ lam) ↔ θ ≤ ((7 : ℝ) / 64))) := by
  intro θ h0 h1
  dsimp only
  constructor
  · constructor
    · intro h
      nlinarith [sq_nonneg (θ - 1 / 4), sq_nonneg (θ + 1 / 4)]
    · intro h
      nlinarith [sq_nonneg (θ - 1 / 4), sq_nonneg (θ + 1 / 4)]
  · constructor
    · intro h
      nlinarith [sq_nonneg (θ - 7 / 64), sq_nonneg (θ + 7 / 64)]
    · intro h
      nlinarith [sq_nonneg (θ - 7 / 64), sq_nonneg (θ + 7 / 64)]
