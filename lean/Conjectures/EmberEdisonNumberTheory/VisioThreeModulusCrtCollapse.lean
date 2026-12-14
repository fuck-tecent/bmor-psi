import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.VisioThreeModulusCrtCollapse.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.VisioThreeModulusCrtCollapse :
    (∀ {p₁ p₂ q₁ q₂ c₂ h N d₀ u : ℤ}
    (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp : p₂ - p₁ = h * c₂)
    (hd₁ : q₁ * c₂ ∣ p₁ * d₀ - N)
    (hd₂ : q₂ * c₂ ∣ p₂ * d₀ - N)
    (hu : p₂ * q₁ ∣ p₁ * q₂ * u - 1)
    (hc : IsCoprime (p₂ * q₁) c₂),
∃ m : ℤ,
      (d₀ : ℚ) / ((q₁ : ℚ) * q₂ * c₂)
        - (N : ℚ) / ((p₂ : ℚ) * q₁ * q₂ * c₂)
        - ((N : ℚ) * h * u) / ((p₂ : ℚ) * q₁) = (m : ℚ)) := by
  exact @SieveParity.crt_collapse_sigma1_rat
