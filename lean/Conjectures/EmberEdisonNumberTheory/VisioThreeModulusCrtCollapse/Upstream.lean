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

theorem crt_collapse_sigma1
    {p₁ p₂ q₁ q₂ c₂ h N d₀ u : ℤ}
    (hp : p₂ - p₁ = h * c₂)
    (hd₁ : q₁ * c₂ ∣ p₁ * d₀ - N)
    (hd₂ : q₂ * c₂ ∣ p₂ * d₀ - N)
    (hu : p₂ * q₁ ∣ p₁ * q₂ * u - 1)
    (hc : IsCoprime (p₂ * q₁) c₂) :
    p₂ * q₁ * q₂ * c₂ ∣ p₂ * d₀ - N - N * h * q₂ * c₂ * u := by
  set A : ℤ := p₂ * d₀ - N - N * h * q₂ * c₂ * u
  obtain ⟨k, hk⟩ := hu
  have hcop_p₁ : IsCoprime p₁ (p₂ * q₁) := ⟨q₂ * u, -k, by linarith⟩
  have hcop_q₂ : IsCoprime (p₂ * q₁) q₂ := ⟨-k, p₁ * u, by linarith⟩
  have hcop_q₂c₂ : IsCoprime (p₂ * q₁) (q₂ * c₂) := hcop_q₂.mul_right hc
  -- Step 1: q₂ * c₂ ∣ A
  have hA_q₂c₂ : q₂ * c₂ ∣ A := by
    have h2 : q₂ * c₂ ∣ N * h * q₂ * c₂ * u := ⟨N * h * u, by ring⟩
    exact dvd_sub hd₂ h2
  -- Step 2: p₂ * q₁ ∣ p₁ * A, hence p₂ * q₁ ∣ A via IsCoprime p₁ (p₂ * q₁)
  have hp₁A : p₂ * q₁ ∣ p₁ * A := by
    have hident : p₁ * A = p₂ * (p₁ * d₀ - N) - N * (h * c₂) * (p₁ * q₂ * u - 1) := by
      dsimp only [A]
      linear_combination N * hp
    rw [hident]
    have h1 : p₂ * q₁ ∣ p₂ * (p₁ * d₀ - N) := by
      obtain ⟨t, ht⟩ := hd₁
      exact ⟨c₂ * t, by linear_combination p₂ * ht⟩
    have h2 : p₂ * q₁ ∣ N * (h * c₂) * (p₁ * q₂ * u - 1) := by
      exact ⟨N * (h * c₂) * k, by linear_combination N * (h * c₂) * hk⟩
    exact dvd_sub h1 h2
  have hA_p₂q₁ : p₂ * q₁ ∣ A := hcop_p₁.symm.dvd_of_dvd_mul_left hp₁A
  -- Step 3: combine coprime divisors (p₂ * q₁) and (q₂ * c₂)
  have hcomb : (p₂ * q₁) * (q₂ * c₂) ∣ A := hcop_q₂c₂.mul_dvd hA_p₂q₁ hA_q₂c₂
  simpa only [mul_assoc] using hcomb

/-- Exact rational mod-1 form of `crt_collapse_sigma1`:
`d₀ / (q₁ q₂ c₂) - N / (p₂ q₁ q₂ c₂) - N h u / (p₂ q₁)` is an exact integer. -/
theorem crt_collapse_sigma1_rat
    {p₁ p₂ q₁ q₂ c₂ h N d₀ u : ℤ}
    (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp : p₂ - p₁ = h * c₂)
    (hd₁ : q₁ * c₂ ∣ p₁ * d₀ - N)
    (hd₂ : q₂ * c₂ ∣ p₂ * d₀ - N)
    (hu : p₂ * q₁ ∣ p₁ * q₂ * u - 1)
    (hc : IsCoprime (p₂ * q₁) c₂) :
    ∃ m : ℤ,
      (d₀ : ℚ) / ((q₁ : ℚ) * q₂ * c₂)
        - (N : ℚ) / ((p₂ : ℚ) * q₁ * q₂ * c₂)
        - ((N : ℚ) * h * u) / ((p₂ : ℚ) * q₁) = (m : ℚ) := by
  obtain ⟨m, hm⟩ := crt_collapse_sigma1 hp hd₁ hd₂ hu hc
  refine ⟨m, ?_⟩
  have hp₂' : (p₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp₂
  have hq₁' : (q₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₁
  have hq₂' : (q₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₂
  have hc₂' : (c₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₂
  have hm' : (p₂ : ℚ) * d₀ - N - N * h * q₂ * c₂ * u = p₂ * q₁ * q₂ * c₂ * m := by
    exact_mod_cast hm
  field_simp [hp₂', hq₁', hq₂', hc₂']
  linarith

end SieveParity
