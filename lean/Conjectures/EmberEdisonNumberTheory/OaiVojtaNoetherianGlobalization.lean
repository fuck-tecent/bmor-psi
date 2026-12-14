import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaNoetherianGlobalization.Geometry_NoetherianInduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaNoetherianGlobalization :
    (∀ {X : Type} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] {B : Set X}
      {ι : Type} [SemilatticeSup ι] [Nonempty ι] (P : X → ι → Prop),
      (∀ x, Monotone (P x)) →
      (∀ Z, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ B →
        ∃ T, IsClosed T ∧ ¬ Z ⊆ T ∧ ∃ j, ∀ x ∈ Z, x ∉ T → P x j) →
      ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ j, ∀ x, x ∉ E → P x j) := by
  exact OAI.NumberTheory.Vojta.Geometry.noetherian_bound
