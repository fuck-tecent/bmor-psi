import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Ideal_Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Smooth_Defs
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

 
structure SNC (f : X ⟶ S) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  smooth : Smooth f
  fg (i : ι) : (D i).FG
  coord (x : X) : ∃ z : {i // x ∈ (D i).support} → X.Os x,
    f.Coord x z ∧ ∀ i : {i // x ∈ (D i).support}, (D i).stalk x = Ideal.span {z i}

end AlgebraicGeometry.Scheme.Hom
