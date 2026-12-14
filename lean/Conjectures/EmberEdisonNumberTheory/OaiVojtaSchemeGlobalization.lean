import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSchemeGlobalization.Geometry_NoetherianInduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaSchemeGlobalization :
    (∀ {X : AlgebraicGeometry.Scheme} [TopologicalSpace.NoetherianSpace X]
      {ι : Type} [SemilatticeSup ι] [Nonempty ι]
      (B : Set X) (P : X → ι → Prop), (∀ x, Monotone (P x)) →
      (∀ {Y : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral Y]
          (f : Quiver.Hom Y X) [AlgebraicGeometry.IsClosedImmersion f],
        f ⁻¹' B ≠ Set.univ → ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧
          ∃ i, ∀ y ∉ T, P (f y) i) →
      ∃ E : Set X, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i) := by
  intro X hX ι hlattice hnonempty B P hmono hstep
  exact OAI.NumberTheory.Vojta.Geometry.globalize B P hmono hstep
