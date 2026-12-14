import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiRayCharacterOrthogonality.DirichletL.RayOrthogonality

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiRayCharacterOrthogonality :
    (by
  classical
  exact
    ∀ (R : Type*) [CommMonoid R] [Finite R] (H : Subgroup Rˣ) (r : R),
      let chars : Subgroup (MulChar R ℂ) := (MulChar.subgroupOrderIsoSubgroupMulChar R ℂ H).ofDual
      letI : Fintype chars := Fintype.ofFinite chars
      (∑ χ : chars, (χ : MulChar R ℂ) r) / (Nat.card (Rˣ ⧸ H) : ℂ) =
        if (∃ u : Rˣ, (u : R) = r ∧ u ∈ H) then (1 : ℂ) else 0) := by
  intro R _ _ H r
  exact OAI.SevenEighths.RayOrthogonality.average_characters H r
