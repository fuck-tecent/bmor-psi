import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints.Geometry_Lang_GenericPoints

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints :
    (∀ {S T X : AlgebraicGeometry.Scheme} (π : Quiver.Hom X S)
      (U : X.Opens) (i : Quiver.Hom T S),
      Set.BijOn (fun x : Quiver.Hom T U.toScheme => CategoryTheory.CategoryStruct.comp x U.ι)
        {x : Quiver.Hom T U.toScheme |
          CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp x U.ι) π = i}
        {x : Quiver.Hom T X | CategoryTheory.CategoryStruct.comp x π = i ∧ Set.range x ⊆ U}) := by
  intro S T X π U i
  exact OAI.NumberTheory.Vojta.Geometry.Lang.points_open π U i
