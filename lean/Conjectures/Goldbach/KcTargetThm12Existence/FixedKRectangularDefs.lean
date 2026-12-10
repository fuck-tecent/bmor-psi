import Conjectures.Goldbach.KcTargetThm12Existence.V26Defs

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

/-- Mean-square control on the coefficient of the remaining factor, in the ranges
used after Cauchy–Schwarz on each nonempty mark scale. -/
def CoeffMeanSquare (N : ℕ) (c : ℕ → ℂ) (W σ : ℝ) : Prop :=
  ∀ U : ℕ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) → U ≤ N →
    ∑ q ∈ Icc 1 U, ‖c q‖ ^ 2 ≤ W * (U : ℝ) * (Real.log (N : ℝ)) ^ (-σ)

/-- The normalized divisor weight of the frozen bilinear statement. -/
noncomputable def fixedKDivisorWeight (N k : ℕ) (lam : ℕ → ℝ) (c : ℕ → ℂ) (u : ℕ) : ℂ := by
  classical
  exact (1 / (Vmass N k lam : ℂ)) *
    ∑ a ∈ (Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u), c (u / a)

/-- Fixed mark count and a rough second coefficient, with mean-square control
of the remaining coefficient and a separate bound on the highest mark scale. -/
def FixedKRectangularBound (θ₂ ζ C E A₀ Alam ν : ℝ) (k : ℕ) : Prop :=
  ∃ A₁ B₁ : ℝ, 0 < A₁ ∧ 2 ≤ B₁ ∧ A₁ + 2 ≤ B₁ ∧
    ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∀ (δ η W σ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 → 0 < W →
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
          lam k ≤ Alam * (Real.log (N : ℝ)) ^ ν →
        ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges N δ η M₁ M₂ a b c₂ d₂ →
        ∀ α β : ℕ → ℂ, Coeffs N C ζ a b c₂ d₂ α β →
        (∀ n ∈ Ioc c₂ d₂, β n ≠ 0 →
          n = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (n.minFac : ℝ)) →
        CondM N A₀ A₁ M₁ α → HypP N A₀ A₁ (lam 1) →
        ∀ c : ℕ → ℂ, CoeffMeanSquare N c W σ →
          ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
            α m * β n * fixedKDivisorWeight N k lam c (N - m * n)‖ ≤
          K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(E / 2 + σ / 2 - ν))

end KcThm26.MinRed
