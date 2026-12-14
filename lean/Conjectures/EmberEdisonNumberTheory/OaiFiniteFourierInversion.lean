import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiFiniteFourierInversion.DirichletL.FiniteFourier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiFiniteFourierInversion :
    (∀ (R : Type*) [CommRing R] [Fintype R] (ψ : AddChar R ℂ),
      ψ.IsPrimitive → ∀ (f : R → ℂ) (x : R),
      (∑ a : R, (∑ y : R, f y * ψ (a * y)) * ψ (-(a * x))) =
        (Fintype.card R : ℂ) * f x) := by
  intro R _ _ ψ hψ f x
  exact OAI.SevenEighths.FiniteFourier.transform_inversion ψ hψ f x
