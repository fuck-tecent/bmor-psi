import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Etale.Basic
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

 
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth

 
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale

 

def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]

end RingHom
