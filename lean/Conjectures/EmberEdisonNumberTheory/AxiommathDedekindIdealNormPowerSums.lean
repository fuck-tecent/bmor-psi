import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindIdealNormPowerSums.InverseNormPowerSums

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Arithmetic/Ideals/InverseNormPowerSums.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathDedekindIdealNormPowerSums : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (p : ℝ), 1 < p →
    (Summable (fun I : Ideal (NumberField.RingOfIntegers K) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-p))) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      (∑' I : Ideal (NumberField.RingOfIntegers K),
        if I ≠ ⊥ ∧ X < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
      ≤ B * X ^ (1 - p)) := by
  classical
  intro K _ _ p hp
  exact ⟨DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power K p hp,
    DedekindZetaZeroFree.LargeSieve.exists_ideal_inverse_power_tail_bound K p hp⟩
