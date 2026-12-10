import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangularDefs

noncomputable section

open scoped BigOperators
open Complex Finset Classical

namespace KcThm26.MinRed

open KcThm26

/-- The refined bilinear bound with a product window. -/
def FixedKRoughWindowBound (θ₂ ζ C E Alam ν : ℝ) (k : ℕ) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧
    ∀ δ η W σ τ : ℝ, 0 < δ → δ ≤ 1 / 2 → 1 / 4 ≤ η → η ≤ 1 / 2 → 0 < W → 0 < τ →
    0 ≤ E / 2 + σ / 2 - ν - τ →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N : ℝ)
    let z := Real.exp (L ^ ζ)
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
      (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
      lam k ≤ Alam * L ^ ν →
    let G := fixedKDivisorWeight N k lam
    ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ ≤ N →
    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
    ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ (n = 1 ∨ z < (n.minFac : ℝ))) →
    ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → CoeffMeanSquare N c W σ →
      ‖∑ m ∈ Ioc a b,
          (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0) *
          ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
            β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-(E / 2 + σ / 2 - ν - τ))

end KcThm26.MinRed
