import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaReducedClosedPresentation.Vojta_Geometry_Birational_ResolutionCriteria

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaReducedClosedPresentation :
    (∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} (i : Y ⟶ X) (j : Z ⟶ X)
      [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Z]
      [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j],
      Set.range i = Set.range j →
      ∃ u : Y ⟶ Z, CategoryTheory.IsIso u ∧ CategoryTheory.CategoryStruct.comp u j = i) := by
  intro X Y Z i j _ _ _ _ h
  exact OAI.NumberTheory.Vojta.Geometry.presentation_iso h
