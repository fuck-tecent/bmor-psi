import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm.SquarefreeGauss

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm :
    (by
  classical
  exact ∀ b : OAI.CubicFirstMoment.Eisenstein, OAI.CubicFirstMoment.primary b →
    let symbol := fun v =>
      ((UniqueFactorizationMonoid.normalizedFactors b).map
        (fun p => OAI.CubicFirstMoment.cubicSymbolAtPrime (OAI.CubicFirstMoment.primaryNormalize p) v)).prod
    let g : ℂ := (Real.sqrt (OAI.CubicFirstMoment.norm b) : ℂ)⁻¹ *
      tsum (fun v : OAI.CubicFirstMoment.Residues b =>
        symbol (OAI.CubicFirstMoment.residueRepresentative b v) *
          OAI.CubicFirstMoment.additivePhase b (OAI.CubicFirstMoment.residueRepresentative b v))
    ‖g‖ = if Squarefree b then 1 else 0) := by
  classical
  intro b hb
  exact OAI.CubicFirstMoment.norm_gauss hb
