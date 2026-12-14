import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaRamifiedNineGauss.Theta_CubicThetaEisensteinResidues
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.CubeExtraction
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.PeriodicPoisson

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 



noncomputable section
open scoped BigOperators
noncomputable local instance oaiDecidableCubicRamifiedNineConductor (p : Prop) : Decidable p :=
  Classical.propDecidable p
namespace CubicFirstMoment

lemma cubicThetaEisensteinWeight_lambda_pow (k : ℕ) (a : Eisenstein) :
    cubicThetaEisensteinWeight (lambdaE^k) a=
      if primary a then (cubicSymbol a lambdaE)^k else 0 := by
  unfold cubicThetaEisensteinWeight
  by_cases ha : primary a
  · rw [ite_eq_left ⟨ha,(primary_coprime_lambda ha).symm.pow_left⟩,ite_eq_left ha,
      cubicSymbol_pow_upper ha]
  · rw [ite_eq_right (fun h => ha h.1),ite_eq_right ha]


end CubicFirstMoment

end

end OAI
