import Mathlib
import Conjectures.Goldbach.KcTargetCor19OneMultiplier.Cor19Main

theorem Conjectures.Goldbach.KcTargetCor19OneMultiplier : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (D β μ γ : ℝ), 0 ≤ D → 0 ≤ β → 0 ≤ μ → β + μ < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ T : Finset ℕ, (∀ N ∈ T, Even N ∧ (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) → (T.card : ℝ) ≤ (Real.log X) ^ β →
      ∀ b m : ℕ, 1 ≤ m → (m : ℝ) ≤ (Real.log X) ^ μ → Nat.Coprime b m →
        ∃ (a : ℕ) (r : Fin k → ℕ), a = ∏ i : Fin k, r i ∧ (∀ i : Fin k, Nat.Prime (r i)) ∧ Function.Injective r ∧
          (∀ N ∈ T, ∀ i : Fin k, ¬ (r i ∣ N)) ∧
          (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (k : ℝ) - 1) / 6) ∧ a % m = b % m ∧
          ∀ N ∈ T, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + a * q) := by
  intro _
  exact GoldbachCor19.cor19_main
