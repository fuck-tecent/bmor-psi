import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance
import Conjectures.Goldbach.LinnikSixSubpowerShift.Bridge

theorem Conjectures.Goldbach.LinnikSixSubpowerShift : (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε) :=
  LinnikShort.full_of_variance Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance
