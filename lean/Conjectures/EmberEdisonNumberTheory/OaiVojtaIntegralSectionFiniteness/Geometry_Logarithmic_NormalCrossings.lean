import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Smooth_SNCDefs
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

 
def SNC (f : X ⟶ S) (D : Set X) : Prop :=
  ∃ (ι : Type) (I : ι → X.IdealSheafData), f.SNC I ∧ ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support

 
def NC (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
    Etale p ∧ x ∈ Set.range p ∧ SNC (p ≫ f) (p ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
