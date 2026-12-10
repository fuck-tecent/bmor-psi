import Conjectures.Goldbach.KcTargetCor110ShortList.GreedyList
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetComparison

theorem Conjectures.Goldbach.KcTargetCor110ShortList : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
  ∃ Ls : Finset ℕ,
    (Ls.card : ℝ) ≤ 40 * Real.log X / Real.log (Real.log X) ∧
    (∀ a ∈ Ls, ∃ r : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧ a = ∏ i : Fin 7, r i) ∧
    (∀ a ∈ Ls, (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (7 : ℝ) - 1) / 6)) ∧
    (∀ a ∈ Ls, ∀ b ∈ Ls, a ≠ b → Nat.Coprime a b) ∧
    ∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
      ∃ p q a : ℕ, a ∈ Ls ∧ Nat.Prime p ∧ Nat.Prime q ∧ N = p + a * q) := by
  rintro ⟨β₀, hβ₀, hLf⟩
  exact GoldbachCor110.greedy_short_list β₀ hβ₀ hLf
    (Filter.eventually_atTop.mp GoldbachCor110.badSet_reciprocal_small)
