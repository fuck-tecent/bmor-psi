import Mathlib
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part067

theorem Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3 : (letI := Classical.propDecidable;
∀ (f : ℕ) (ε : ℝ), 1 ≤ f → 0 < ε →
  ∃ (a₂ a₁ a₀ C : ℝ),
    a₂ = (6 / (Real.pi ^ 2)) * (∑ d ∈ Nat.divisors f, (1 : ℝ) / (d : ℝ)) ∧
    0 < C ∧
    ∀ (M : ℕ), 2 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M,
          ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) -
        (M : ℝ) * (a₂ * (Real.log (M : ℝ)) ^ 2 + a₁ * Real.log (M : ℝ) + a₀)| ≤
        C * ((M : ℝ) ^ (((2 : ℝ) / 3) + ε))) := by
  exact DiAdditiveResearch.Arithmetic.frozen_divisor_estimate
