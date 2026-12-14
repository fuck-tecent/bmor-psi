import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.VisioFourVariableCramerElimination.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.VisioFourVariableCramerElimination :
    (∀ {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ c₂ c₂' h h' d d' m₁ m₂ N : ℤ}
    (hN : N ≠ 0) (hp₁ : p₁ ≠ 0) (hp₃ : p₃ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₂' : c₂' ≠ 0)
    (hcop : IsCoprime N m₁)
    (heq₁ : p₁ * d + q₁ * c₂ * m₁ = N)
    (heq₂ : p₂ * d + q₂ * c₂ * m₂ = N)
    (heq₃ : p₃ * d' + q₃ * c₂' * m₁ = N)
    (heq₄ : p₄ * d' + q₄ * c₂' * m₂ = N)
    (hdiff₁ : p₂ - p₁ = h * c₂)
    (hdiff₂ : p₄ - p₃ = h' * c₂'),
∃ k : ℤ,
      (p₁ * q₂) * (p₄ * q₃) - (p₂ * q₁) * (p₃ * q₄) = k * N ∧
      k * m₁ = h' * p₁ * q₂ - h * p₃ * q₄ ∧
      k * m₂ = h' * p₂ * q₁ - h * p₄ * q₃ ∧
      k * d = q₂ * p₄ * q₃ - q₁ * p₃ * q₄ - h' * c₂ * q₁ * q₂ ∧
      k * d' = p₁ * q₂ * q₃ - p₂ * q₁ * q₄ + h * c₂' * q₃ * q₄) := by
  exact @SieveParity.cramer_bijection_sigma2
