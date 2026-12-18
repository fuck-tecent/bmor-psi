import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_Ample
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_Projective
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

 


def Big (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L ^ n).Reg s ∧ (∃ x, IsUnit (s x)) ∧ IsAffineOpen (X.unitOpen s)

 
def Eff (L : X.Line) : Prop :=
  ∃ s : X.Raw, L.Reg s ∧ ∃ x, IsUnit (s x)

 
def QEff (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Eff (L ^ n)

end OAI.NumberTheory.Vojta.Geometry
