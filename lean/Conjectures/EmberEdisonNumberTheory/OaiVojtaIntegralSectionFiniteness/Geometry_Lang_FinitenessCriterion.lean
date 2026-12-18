import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Lang_AdmissibleSets
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Exceptional_LogGeneralType
import Mathlib.NumberTheory.NumberField.Basic
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Lang

def Finiteness (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K) [IsProjective p]
    {D : Set X} (_ : IsClosed D) {P : Set (Sp K ⟶ X)},
    Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptional p D) → P.Finite

def NumberFieldFiniteness : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (p : X ⟶ Sp K) [IsProjective p]
    [GeometricallyIntegral p] [Nontrivial X]
    {D : Set X} (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral p D)
    {P : Set (Sp K ⟶ X)},
    Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptional p D) → P.Finite

end OAI.NumberTheory.Vojta.Geometry.Lang
