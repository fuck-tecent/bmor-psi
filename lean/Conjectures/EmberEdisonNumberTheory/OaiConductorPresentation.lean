import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiConductorPresentation.DirichletL.ConductorPresentation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiConductorPresentation :
    (by
  classical
  exact
    ∀ (A : Type*) [CommRing A] [IsDedekindDomain A] [Infinite A]
      (M : Ideal A) [Finite (A ⧸ M)] (χ : MulChar (A ⧸ M) ℂ),
      ∃ (K : Ideal A) (φ : MulChar (A ⧸ K) ℂ),
        M ≤ K ∧ K ≠ ⊥ ∧
          (∀ I : Ideal (A ⧸ K), I ≠ ⊥ →
            ∃ u : (A ⧸ K)ˣ, (u : A ⧸ K) - 1 ∈ I ∧ φ (u : A ⧸ K) ≠ 1) ∧
          K.absNorm ≤ M.absNorm ∧
          ∀ a : A, χ (Ideal.Quotient.mk M a) =
            if IsUnit (Ideal.Quotient.mk M a) then φ (Ideal.Quotient.mk K a) else 0) := by
  intro A _ _ _ M _ χ
  exact OAI.SevenEighths.ConductorPresentation.exists_primitive_presentation M χ
