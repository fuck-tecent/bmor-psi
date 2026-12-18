import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_NormalCrossings
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_BoundaryLine
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_DeterminantLine
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Log_LogSch
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Log_FormsSh
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

 
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

 

def canonical (f : X ⟶ S) : X.Line :=
  (cotangent f).detLine

 
def logCanonical (f : X ⟶ S) (D : Set X) : X.Line :=
  canonical f * boundaryLine D

 

def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end OAI.NumberTheory.Vojta.Geometry
