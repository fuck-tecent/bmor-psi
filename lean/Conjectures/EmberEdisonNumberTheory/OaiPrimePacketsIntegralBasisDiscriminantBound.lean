import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsIntegralBasisDiscriminantBound.DiscriminantBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsIntegralBasisDiscriminantBound :
    (∀ (K I : Type) [Field K] [NumberField K] [Fintype I] [DecidableEq I]
      (b : Module.Basis I ℚ K), (∀ i, IsIntegral ℤ (b i)) →
      ∀ B : ℝ, 0 ≤ B → (∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (b i)‖ ≤ B) →
        |(NumberField.discr K : ℝ)| ≤ ((Fintype.card I).factorial * B ^ Fintype.card I) ^ 2) := by
  intro K I _ _ _ _ b hb B hB hheight
  have h := OAI.PrimeDegreePackets.abs_discr_le_integral_basis_height
    (K := K) (I := I) b hb (B := B) hB hheight
  exact h
