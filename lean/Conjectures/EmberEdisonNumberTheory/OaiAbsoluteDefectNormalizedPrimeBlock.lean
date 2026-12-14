import Conjectures.EmberEdisonNumberTheory.OaiAbsoluteDefectNormalizedPrimeBlock.AbsoluteDefect_NormalizedPrimeBlockBudget

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiAbsoluteDefectNormalizedPrimeBlock :
    (∀ (P Q : Finset ℕ) (D X A K : ℕ) (κ : ℝ), 0 < X → 0 < A → 0 < κ →
      let r := ((X / A : ℕ) : ℝ)
      let L := P.sum (fun p => (p : ℝ)⁻¹)
      let B : ℝ → ℝ → ℝ := fun u v =>
        (u * (2 / L ^ 2) + 2 ^ P.card * v) *
          (u * Q.card + (Q.card : ℝ) ^ 2 * ((2 * v + 4 * u * K / D) / κ))
      Real.sqrt (B r 1) / (X : ℝ) ≤ Real.sqrt (B (A : ℝ)⁻¹ (X : ℝ)⁻¹)) := by
  intro P Q D X A K κ hX hA hκ
  dsimp only
  simpa only [OAI.OrdinaryCorrelations.SourcePrimeFactor.primeBlockBudget, OAI.OrdinaryCorrelations.SourcePrimeFactor.normalizedPrimeBlockBudget,
    mul_one, div_eq_mul_inv] using OAI.OrdinaryCorrelations.SourcePrimeFactor.prime_block_normalized_budget P Q D X A K hX hA hκ
