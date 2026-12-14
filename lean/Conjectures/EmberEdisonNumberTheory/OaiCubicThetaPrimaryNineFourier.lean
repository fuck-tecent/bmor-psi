import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryClassesModNine.Theta_CubicThetaPrimaryResidueNine
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.PeriodicPoisson
import Conjectures.EmberEdisonNumberTheory.OaiPattersonEisensteinAdditiveLargeSieve.Estimates_PrimaryHeckeCharacter
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryNineFourier.Theta_CubicThetaPrimaryNineFourier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryNineFourier :
    (by
  classical
  let ψ := fun x : OAI.CubicFirstMoment.Residues 9 =>
    (Real.fourierChar (OAI.CubicFirstMoment.tracePair (OAI.CubicFirstMoment.residueRepresentative 9 x : ℂ)
      (1 / (9 * OAI.CubicFirstMoment.traceLambda))) : ℂ)
  exact ∀ h : OAI.CubicFirstMoment.Eisenstein,
    (∑' x : OAI.CubicFirstMoment.Residues 9,
      if OAI.CubicFirstMoment.primary (OAI.CubicFirstMoment.residueRepresentative 9 x) then
        ψ (Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus (9 : OAI.CubicFirstMoment.Eisenstein)) h * x) else 0) =
    if (3 : OAI.CubicFirstMoment.Eisenstein) ∣ h then 9 * ψ (Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus (9 : OAI.CubicFirstMoment.Eisenstein)) h) else 0) := by
  exact OAI.CubicFirstMoment.cubicThetaPrimaryNine_fourier
