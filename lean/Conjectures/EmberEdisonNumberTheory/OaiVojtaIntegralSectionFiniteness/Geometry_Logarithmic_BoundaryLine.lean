import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Ideal_Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_LineScheme
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

 

def cartierPair (I : X.IdealSheafData) : X.Line × X.Raw :=
  Classical.epsilon fun p => p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}

 
def cartierLine (I : X.IdealSheafData) : X.Line := (cartierPair I).1

 
def cartierSection (I : X.IdealSheafData) : X.Raw := (cartierPair I).2

 
def boundaryIdeal (D : Set X) : X.IdealSheafData :=
  vanishingIdeal ⟨closure D, isClosed_closure⟩

 

def boundaryLine (D : Set X) : X.Line :=
  cartierLine (boundaryIdeal D)

def boundarySection (D : Set X) : X.Raw :=
  cartierSection (boundaryIdeal D)

end OAI.NumberTheory.Vojta.Geometry
