import Conjectures.Goldbach.LinnikFiveUnconditional
import Conjectures.Goldbach.PintzRuzsaHeathBrownPuchtaLinnikPowersOfTwo.Representation

theorem Conjectures.Goldbach.PintzRuzsaHeathBrownPuchtaLinnikPowersOfTwo : (letI := Classical.propDecidable;
(∃ N₈ : ℕ, 20 ≤ N₈ ∧
  ∀ N : ℕ, N₈ ≤ N → N % 2 = 0 →
    ∃ p₁ ∈ Finset.Icc 3 N, ∃ p₂ ∈ Finset.Icc 3 N, ∃ ν : Fin 8 → ℕ,
      p₁.Prime ∧ p₂.Prime ∧ (∀ i : Fin 8, 1 ≤ ν i) ∧
      p₁ + p₂ + (∑ i : Fin 8, (2 ^ (ν i))) = N) ∧
(∃ N₁₃ : ℕ, 30 ≤ N₁₃ ∧
  ∀ N : ℕ, N₁₃ ≤ N → N % 2 = 0 →
    ∃ p₁ ∈ Finset.Icc 3 N, ∃ p₂ ∈ Finset.Icc 3 N, ∃ ν : Fin 13 → ℕ,
      p₁.Prime ∧ p₂.Prime ∧ (∀ i : Fin 13, 1 ≤ ν i) ∧
      p₁ + p₂ + (∑ i : Fin 13, (2 ^ (ν i))) = N)) := by
  exact LinnikPadding.from_five Conjectures.Goldbach.LinnikFiveUnconditional
