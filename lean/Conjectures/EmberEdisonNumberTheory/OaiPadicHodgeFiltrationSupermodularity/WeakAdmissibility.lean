import Mathlib.LinearAlgebra.Determinant
import Mathlib.Basic.Real.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.PadicHodge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

 
structure FiniteFiltration (F : ℤ → Submodule K V) : Prop where
  anti : Antitone F
  high : ∃ i, F i = ⊥
  low : ∃ i, F i = ⊤

 
def hodgeNumber (F : ℤ → Submodule K V) (U : Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * ((Module.finrank K ↥(U ⊓ F i) : ℤ) -
    (Module.finrank K ↥(U ⊓ F (i+1)) : ℤ))

 

structure WeaklyAdmissible (abs : K → ℝ) (b : ℝ) (F : ℤ → Submodule K V)
    (φ : Module.End K V) : Prop where
  filtration : FiniteFiltration F
  bound (U : Submodule K V) (h : ∀ x ∈ U, φ x ∈ U) :
    abs ((φ.restrict (fun {x} => h x)).det) ≤ b ^ hodgeNumber F U
  whole : abs φ.det = b ^ hodgeNumber F ⊤

end OAI.NumberTheory.PadicHodge
