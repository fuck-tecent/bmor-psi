import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioChenDivisorCoefficientUniformBound.ZeroZ0ChenWeightedLiouville

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/ZeroZ0ChenWeightedLiouville.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioChenDivisorCoefficientUniformBound : (∀ (d z₀ K : ℕ) (lamMinus : ℝ) (lamPlus : ℕ → ℝ),
      1 ≤ d → 2 ≤ z₀ → d < z₀ ^ (K + 1) → |lamMinus| ≤ 1 → (∀ q ∈ d.primeFactors.filter (fun q => z₀ ≤ q), |lamPlus q| ≤ 1) →
      ((let F : Finset ℕ := d.primeFactors.filter (fun q => z₀ ≤ q)
        F.card ≤ K ∧ |lamMinus - (1 / 2 : ℝ) * ∑ q ∈ F, lamPlus q| ≤ 1 + (K : ℝ) / 2))) := by
  intro d z₀ K lamMinus lamPlus hd hz₀ hd_ub hM hP
  intro F
  exact SieveParity.ZeroZ0ChenWeightedLiouville.chen_divisor_coeff_uniform_bound d z₀ K hd hz₀ hd_ub lamMinus lamPlus hM hP
