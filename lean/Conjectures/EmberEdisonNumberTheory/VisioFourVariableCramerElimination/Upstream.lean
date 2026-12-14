import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

namespace SieveParity

open scoped BigOperators

theorem cramer_bijection_sigma2
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ c₂ c₂' h h' d d' m₁ m₂ N : ℤ}
    (hN : N ≠ 0) (hp₁ : p₁ ≠ 0) (hp₃ : p₃ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₂' : c₂' ≠ 0)
    (hcop : IsCoprime N m₁)
    (heq₁ : p₁ * d + q₁ * c₂ * m₁ = N)
    (heq₂ : p₂ * d + q₂ * c₂ * m₂ = N)
    (heq₃ : p₃ * d' + q₃ * c₂' * m₁ = N)
    (heq₄ : p₄ * d' + q₄ * c₂' * m₂ = N)
    (hdiff₁ : p₂ - p₁ = h * c₂)
    (hdiff₂ : p₄ - p₃ = h' * c₂') :
    ∃ k : ℤ,
      (p₁ * q₂) * (p₄ * q₃) - (p₂ * q₁) * (p₃ * q₄) = k * N ∧
      k * m₁ = h' * p₁ * q₂ - h * p₃ * q₄ ∧
      k * m₂ = h' * p₂ * q₁ - h * p₄ * q₃ ∧
      k * d = q₂ * p₄ * q₃ - q₁ * p₃ * q₄ - h' * c₂ * q₁ * q₂ ∧
      k * d' = p₁ * q₂ * q₃ - p₂ * q₁ * q₄ + h * c₂' * q₃ * q₄ := by
  set D : ℤ := (p₁ * q₂) * (p₄ * q₃) - (p₂ * q₁) * (p₃ * q₄)
  -- Eliminate d and d'
  have hlin₁_c : c₂ * (p₂ * q₁ * m₁ - p₁ * q₂ * m₂) = c₂ * (h * N) := by
    linear_combination p₂ * heq₁ - p₁ * heq₂ + N * hdiff₁
  have hlin₁ : p₂ * q₁ * m₁ - p₁ * q₂ * m₂ = h * N := mul_left_cancel₀ hc₂ hlin₁_c
  have hlin₂_c : c₂' * (p₄ * q₃ * m₁ - p₃ * q₄ * m₂) = c₂' * (h' * N) := by
    linear_combination p₄ * heq₃ - p₃ * heq₄ + N * hdiff₂
  have hlin₂ : p₄ * q₃ * m₁ - p₃ * q₄ * m₂ = h' * N := mul_left_cancel₀ hc₂' hlin₂_c
  -- Solve 2x2 system for D * m₁ and D * m₂
  have hDm₁ : D * m₁ = (h' * p₁ * q₂ - h * p₃ * q₄) * N := by
    dsimp only [D]
    linear_combination p₁ * q₂ * hlin₂ - p₃ * q₄ * hlin₁
  have hDm₂ : D * m₂ = (h' * p₂ * q₁ - h * p₄ * q₃) * N := by
    dsimp only [D]
    linear_combination p₂ * q₁ * hlin₂ - p₄ * q₃ * hlin₁
  -- Derive N ∣ D from N ∣ D * m₁ and IsCoprime N m₁
  have hN_dvd_Dm₁ : N ∣ D * m₁ := ⟨h' * p₁ * q₂ - h * p₃ * q₄, by linarith⟩
  have hN_dvd_D : N ∣ D := hcop.dvd_of_dvd_mul_right hN_dvd_Dm₁
  obtain ⟨k, hk⟩ := hN_dvd_D
  have hD_eq : D = k * N := by linarith
  -- Recover k * m₁ and k * m₂ by cancelling N ≠ 0
  have hkm₁ : k * m₁ = h' * p₁ * q₂ - h * p₃ * q₄ := by
    apply mul_right_cancel₀ hN
    linear_combination hDm₁ - m₁ * hD_eq
  have hkm₂ : k * m₂ = h' * p₂ * q₁ - h * p₄ * q₃ := by
    apply mul_right_cancel₀ hN
    linear_combination hDm₂ - m₂ * hD_eq
  -- Recover k * d by multiplying heq₁ by k and cancelling p₁ ≠ 0
  have hkd : k * d = q₂ * p₄ * q₃ - q₁ * p₃ * q₄ - h' * c₂ * q₁ * q₂ := by
    apply mul_left_cancel₀ hp₁
    apply mul_right_cancel₀ hN
    dsimp only [D] at hD_eq
    linear_combination (k * N) * heq₁ - (q₁ * c₂ * N) * hkm₁ - N * hD_eq
      - (q₁ * p₃ * q₄ * N) * hdiff₁
  -- Recover k * d' by multiplying heq₃ by k and cancelling p₃ ≠ 0
  have hkd' : k * d' = p₁ * q₂ * q₃ - p₂ * q₁ * q₄ + h * c₂' * q₃ * q₄ := by
    apply mul_left_cancel₀ hp₃
    apply mul_right_cancel₀ hN
    dsimp only [D] at hD_eq
    linear_combination (k * N) * heq₃ - (q₃ * c₂' * N) * hkm₁ - N * hD_eq
      + (p₁ * q₂ * q₃ * N) * hdiff₂
  exact ⟨k, hD_eq, hkm₁, hkm₂, hkd, hkd'⟩

end SieveParity
