import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.CubicFirstMoment
noncomputable section
open Set

def GammaInverseFiniteOrder (a b : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Icc a b →
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp (B*(1+|s.im|)^2)

end
end OAI.CubicFirstMoment
