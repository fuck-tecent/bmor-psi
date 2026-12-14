import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSchemeGlobalization.Geo_Smooth_Dimension
import Conjectures.EmberEdisonNumberTheory.OaiVojtaNoetherianGlobalization.Geometry_NoetherianInduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

universe u

lemma exists_closed_subvar {X : Scheme.{u}} {Z : Set X} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = Z := by
  exact ⟨_, (vanishingIdeal (⟨Z, hz⟩ : Closeds X)).subschemeι, integral_vanishingIdeal hi,
    inferInstance, by simp⟩

 


lemma globalize {X : Scheme.{u}} [NoetherianSpace X] {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (B : Set X) (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f],
      f ⁻¹' B ≠ Set.univ → ∃ T, IsClosed T ∧ T ≠ Set.univ ∧ ∃ i, ∀ y ∉ T, P (f y) i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  refine noetherian_bound P mono ?_
  intro Z hc hi hn
  obtain ⟨Y, f, _, _, rfl⟩ := exists_closed_subvar hc hi
  obtain ⟨T, ht, ne, i, h⟩ := step f (mt Set.preimage_eq_univ_iff.mp hn)
  refine ⟨_, f.isClosedEmbedding.isClosedMap T ht, ?_, i, ?_⟩
  · rwa [← Set.preimage_eq_univ_iff, Set.preimage_image_eq _ f.isClosedEmbedding.injective]
  · rintro _ ⟨y, rfl⟩ hy
    exact h y (fun h => hy ⟨_, h, rfl⟩)

end OAI.NumberTheory.Vojta.Geometry
