import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioHeckePrimePowerLowerBound.Satake

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/SmoothMovingHeckeShift.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioHeckePrimePowerLowerBound : (∀ (p σ : ℝ) (α β : ℂ) (r : ℕ),
      2 ≤ p → 0 < σ → ‖α‖ = p ^ σ → ‖β‖ = p ^ (-σ) →
      2 ≤ p ^ (((r : ℝ) + 1) * σ) →
      (3 / 8 : ℝ) * p ^ ((r : ℝ) * σ) ≤
        ‖∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)‖) := by
  intro p σ α β r hp hσ hα hβ hsize
  exact SieveParity.SmoothMovingHeckeShift.hecke_prime_power_lower_bound_three_eighths r hp hσ hα hβ hsize
