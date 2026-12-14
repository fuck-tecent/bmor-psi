import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovByZeroDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangPrimitiveCharacterMaximalMean :
    (∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Real.log x → 1 ≤ Q →
      Q ≤ x ^ (1 / 2 : ℝ) / (Real.log x) ^ (⌈A⌉₊ + 11) →
      (Finset.Icc 2 ⌊Q⌋₊).sum (fun q => (q.totient : ℝ)⁻¹ *
        (@Finset.filter (DirichletCharacter ℂ q) (fun χ => χ.IsPrimitive)
          (fun χ => Classical.propDecidable χ.IsPrimitive) Finset.univ).sum
          (fun χ => LixiangAnalyticNumberTheory.PrimeDistribution.maximalPsiCharNorm x χ)) ≤ C * x / (Real.log x) ^ A) := by
  intro A
  obtain ⟨C, hC, h⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.primitive_maximal_mean_by_zero_density A
  exact ⟨C, hC, fun x Q hx hl hQ hcut => h hx hl hQ hcut⟩
