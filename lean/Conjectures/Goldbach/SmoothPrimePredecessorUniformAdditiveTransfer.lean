import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle052

theorem Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer : by
  classical
  exact
    let term : ℕ → ℝ → ℂ := fun p a =>
      (Real.log (p : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
    let primes : ℕ → Finset ℕ := fun X =>
      (Finset.Icc 3 (2 * X)).filter Nat.Prime
    let smooth : ℕ → Finset ℕ := fun X =>
      (primes X).filter (fun p : ℕ =>
        ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ 2 * X)
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ,
      ‖(∑ p ∈ smooth X, term p a) -
        ((1 - Real.log 2 : ℝ) : ℂ) * (∑ p ∈ primes X, term p a)‖ ≤ ε * (X : ℝ) :=
  SmoothPred.Assembly.completed_exact_goal
