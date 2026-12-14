import Conjectures.EmberEdisonNumberTheory.OaiPiWeightedPolynomialSubstitution.Approximation_WeightedSliceDegree

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiWeightedPolynomialSubstitution :
    (∀ (C E ι σ : Type) [Field C] [Field E] [Algebra C E]
      (ρ : ι → ℝ) (κ : σ → ℝ) (g : ι → MvPolynomial σ E),
      (∀ i, ∀ d ∈ (g i).support, Finsupp.weight κ d ≤ ρ i) →
      ∀ (N : ℝ) (p : MvPolynomial ι C),
      (∀ d ∈ p.support, Finsupp.weight ρ d ≤ N) →
      ∀ e ∈ (MvPolynomial.aeval g p).support, Finsupp.weight κ e ≤ N) := by
  intro C E ι σ _ _ _ ρ κ g hg N p hp
  have h := OAI.PiExponent.WeightedSliceDegree.supportBound_aeval
    (C := C) (E := E) (ι := ι) (σ := σ) ρ κ g hg N p hp
  exact h
