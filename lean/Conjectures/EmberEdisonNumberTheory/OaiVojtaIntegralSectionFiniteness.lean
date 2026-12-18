import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Lang_IntegralFiniteness

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAIMath.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Lang/IntegralFiniteness.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness : (∀ {A B : Type} [CommRing A] [CommRing B] [IsReduced A]
    {X : AlgebraicGeometry.Scheme.{0}}
    (m : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of A)))
    [AlgebraicGeometry.IsSeparated m] (a : A →+* B), Function.Injective a →
    ∀ (s t : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of A)) X),
      CategoryTheory.CategoryStruct.comp s m = CategoryTheory.CategoryStruct.comp t m →
      let η := AlgebraicGeometry.Spec.map (CommRingCat.ofHom a)
      CategoryTheory.CategoryStruct.comp η s = CategoryTheory.CategoryStruct.comp η t → s = t) := by
  intro A B _ _ _ X m separated a ha s t hst η hη
  haveI : AlgebraicGeometry.IsDominant η :=
    OAI.NumberTheory.Vojta.Geometry.dominant_Sp a ha
  exact AlgebraicGeometry.ext_of_isDominant_of_isSeparated m hst η hη
