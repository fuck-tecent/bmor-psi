import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedUnitGauss.Estimates_CubicSupplementaryPeriodicityProof
import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedNineGauss.Estimates_RamifiedCubicValues

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 

noncomputable section
namespace CubicFirstMoment

lemma cubicSymbol_neg_two_omega : cubicSymbol (-2:Eisenstein) omegaE = omega := by
  rw [cubicSymbol_omega_norm primary_neg_two,normNat_neg_two]
  norm_num

lemma cubicSymbol_seven_factor_omega : cubicSymbol (1+3*omegaE) omegaE = omega^2 := by
  rw [cubicSymbol_omega_norm primary_seven_factor,normNat_seven_factor]
  norm_num

end CubicFirstMoment

end

end OAI
