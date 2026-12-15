import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.OpenSquare

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/LocalAlgebra/IdealPullbackOpenSquare.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare : (∀ {X Y X' Y' : AlgebraicGeometry.Scheme.{0}}
  (f : Quiver.Hom Y X) (j : Quiver.Hom X' X) (k : Quiver.Hom Y' Y)
  (f' : Quiver.Hom Y' X'),
  CategoryTheory.CategoryStruct.comp k f = CategoryTheory.CategoryStruct.comp f' j →
  ∀ I : X.IdealSheafData, (I.comap f).comap k = (I.comap j).comap f') := by
  intro X Y X' Y' f j k f' h I
  exact OAI.PiExponent.IdealSectionRestriction.squareIdeal f j k f' h I
