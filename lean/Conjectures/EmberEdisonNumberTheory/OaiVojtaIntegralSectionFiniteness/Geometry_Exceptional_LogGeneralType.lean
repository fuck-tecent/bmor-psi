import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Birational_Resolution
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_CanonicalBundle
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

 

def LogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolves π D f ∧ Big (logCanonical (f ≫ π) (f ⁻¹' D))

 



def badUnion (π : X ⟶ Sp k) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : Nontrivial Y) (i : Y ⟶ X),
    IsClosedImmersion i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ LogGeneral (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

abbrev geomBase (k : Type) [Field k] : Sp (AlgebraicClosure k) ⟶ Sp k :=
  Sp.map (algebraMap k _)
abbrev geom (π : X ⟶ Sp k) := pullback π (geomBase k)
abbrev geomProj (π : X ⟶ Sp k) : geom π ⟶ X := pullback.fst _ _
abbrev geomπ (π : X ⟶ Sp k) : geom π ⟶ Sp (AlgebraicClosure k) := pullback.snd _ _

 
def GeomLogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  LogGeneral (geomπ π) (geomProj π ⁻¹' D)

 

def exceptional (π : X ⟶ Sp k) (D : Set X) : Set X :=
  geomProj π '' badUnion (geomπ π) (geomProj π ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
