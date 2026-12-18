import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Birational_Morphism
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_LineBundle_Positivity
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_NormalCrossings
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

 


structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  projective : IsProjective (f ≫ π)
  birat : Birat f
  snc : SNC (f ≫ π) (f ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
