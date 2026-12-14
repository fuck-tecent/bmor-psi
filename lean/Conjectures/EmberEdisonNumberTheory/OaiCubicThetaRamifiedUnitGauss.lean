import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedNineGauss.Theta_CubicThetaRamifiedNineGauss
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedUnitGauss.Theta_CubicThetaRamifiedUnitGauss

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedUnitGauss :
    (by
  classical
  let ψ := OAI.CubicFirstMoment.residueFourierChar (9 : OAI.CubicFirstMoment.Eisenstein) (by norm_num)
  let red := Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus (9 : OAI.CubicFirstMoment.Eisenstein))
  exact ∀ (j r : ℕ) (h : OAI.CubicFirstMoment.Eisenstein),
    (∑' x : OAI.CubicFirstMoment.Residues 9,
      OAI.CubicFirstMoment.cubicThetaEisensteinWeight (OAI.CubicFirstMoment.lambdaE ^ j) (OAI.CubicFirstMoment.residueRepresentative 9 x) *
        (OAI.CubicFirstMoment.cubicSymbol (OAI.CubicFirstMoment.residueRepresentative 9 x) OAI.CubicFirstMoment.omegaE) ^ r * ψ (red h * x)) =
      if (3 : OAI.CubicFirstMoment.Eisenstein) ∣ h + 2 * (j : OAI.CubicFirstMoment.Eisenstein) + OAI.CubicFirstMoment.lambdaE * (r : OAI.CubicFirstMoment.Eisenstein)
      then 9 * ψ (red h) else 0) := by
  classical
  dsimp only
  intro j r h
  change OAI.CubicFirstMoment.cubicThetaRamifiedUnitNineGauss j r h = _
  exact OAI.CubicFirstMoment.cubicThetaRamifiedUnitNineGauss_eq j r h
