import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.CubicFirstMoment
noncomputable section
open Set

def angularGammaFEQuotient (k : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma (1-s+(k:ℂ))/Complex.Gamma (s+(k:ℂ))

 

def AngularGammaQuotientStripBound (k a : ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ σ ∈ Icc a (1/2:ℝ), ∀ u : ℝ,
    ‖angularGammaFEQuotient k (σ+(u:ℂ)*Complex.I)‖ ≤ C*(1+|u|)^N

end
end OAI.CubicFirstMoment
