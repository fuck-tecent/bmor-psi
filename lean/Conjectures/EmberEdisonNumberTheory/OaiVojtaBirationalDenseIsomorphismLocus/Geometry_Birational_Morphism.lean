import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}}

 
def Birat (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{u}) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

 
def isoLocus (f : X ⟶ Y) : Y.Opens :=
  ⨆ (U : Y.Opens) (_ : IsIso (f ∣_ U)), U

end OAI.NumberTheory.Vojta.Geometry
