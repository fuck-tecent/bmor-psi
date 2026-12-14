import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussPrimitiveNorm.PrimitiveGauss

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGaussPrimitiveNorm :
    (∀ {R : Type} [CommRing R] [Fintype R] (χ : MulChar R ℂ),
      (∀ J : Ideal R, (∃ ρ : MulChar (R ⧸ J) ℂ,
        ∀ u : Rˣ, ρ (Ideal.Quotient.mk J u) = χ u) → J = ⊥) →
      ∀ ψ : AddChar R ℂ, ψ.IsPrimitive → ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card R)) := by
  intro R _ _ χ hχ ψ hψ
  exact OAI.CubicFirstMoment.HeckeTheta.primitive_gaussSum_norm χ hχ ψ hψ
