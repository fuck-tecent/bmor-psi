import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryNineFourier
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.MixedPoisson
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.CubeExtraction
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.LatticePoisson
import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimaryPrimeNumberTheorem.Estimates_PrimaryPrimePNTProofSplitting
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedNineGauss.Theta_CubicThetaRamifiedNineGauss

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedNineGauss :
    (by
  classical
  let ψ := OAI.CubicFirstMoment.residueFourierChar (9 : OAI.CubicFirstMoment.Eisenstein) (by norm_num)
  let red := Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus (9 : OAI.CubicFirstMoment.Eisenstein))
  exact ∀ (j : ℕ) (h : OAI.CubicFirstMoment.Eisenstein),
    (∑' x : OAI.CubicFirstMoment.Residues 9,
      (if OAI.CubicFirstMoment.primary (OAI.CubicFirstMoment.residueRepresentative 9 x) ∧
          IsCoprime (OAI.CubicFirstMoment.lambdaE ^ j) (OAI.CubicFirstMoment.residueRepresentative 9 x)
        then OAI.CubicFirstMoment.cubicSymbol (OAI.CubicFirstMoment.residueRepresentative 9 x) (OAI.CubicFirstMoment.lambdaE ^ j) else 0) *
        ψ (red h * x)) =
      if (3 : OAI.CubicFirstMoment.Eisenstein) ∣ h + 2 * (j : OAI.CubicFirstMoment.Eisenstein) then 9 * ψ (red h) else 0) := by
  classical
  dsimp only
  intro j h
  change OAI.CubicFirstMoment.cubicThetaRamifiedNineGauss j h = _
  exact OAI.CubicFirstMoment.cubicThetaRamifiedNineGauss_eq j h
