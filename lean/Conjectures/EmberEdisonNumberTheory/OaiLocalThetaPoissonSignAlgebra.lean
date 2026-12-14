import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiLocalThetaPoissonSignAlgebra.Mellin_LocalNonvanishing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalThetaPoissonSignAlgebra :
    (∀ g₁ g₂ gminus G α ε t : ℂ,
      α * star α = 1 → g₁ * star g₁ = 1 → g₁ * g₂ = -α * G → g₁ * gminus = ε →
      (-star g₁) * G * t = (star α * g₂) * t ∧
      (-gminus) * G * t = ε * (star α * g₂) * t ∧
      (-g₁) * star G * t⁻¹ = (α * star g₂) * t⁻¹ ∧
      (-star gminus) * star G * t⁻¹ = star ε * (α * star g₂) * t⁻¹) := by
  exact OAI.LocalMellin.pairing_algebra
