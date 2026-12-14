import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Remainder
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MainTerm

theorem Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12 : (letI := Classical.propDecidable;
∀ (f : ℕ) (ε : ℝ), 1 ≤ f → 0 < ε →
  ∃ (a₂ a₁ a₀ C : ℝ),
    a₂ = (6 / (Real.pi ^ 2)) * (∑ d ∈ Nat.divisors f, (1 : ℝ) / (d : ℝ)) ∧
    0 < C ∧
    ∀ (M : ℕ), 2 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M,
          ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) -
        (M : ℝ) * (a₂ * (Real.log (M : ℝ)) ^ 2 + a₁ * Real.log (M : ℝ) + a₀)| ≤
        C * ((M : ℝ) ^ (((11 : ℝ) / 12) + ε))) := by
  exact Estermann.frozen_of_parts Estermann.remainder_proved Estermann.main_proved
