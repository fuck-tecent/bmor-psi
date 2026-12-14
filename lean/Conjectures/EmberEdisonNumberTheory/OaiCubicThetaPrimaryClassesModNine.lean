import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryClassesModNine.Theta_CubicThetaPrimaryResidueNine

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryClassesModNine :
    (Nat.card {x : OAI.CubicFirstMoment.Residues (9 : OAI.CubicFirstMoment.Eisenstein) //
      OAI.CubicFirstMoment.primary (OAI.CubicFirstMoment.residueRepresentative 9 x)} = 9) := by
  exact OAI.CubicFirstMoment.cubicThetaPrimaryNine_card
