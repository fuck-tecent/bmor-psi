import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
noncomputable local instance oaiDecidableCubicRamifiedNineWeight (p : Prop) : Decidable p :=
  Classical.propDecidable p
namespace CubicFirstMoment

def cubicThetaEisensteinWeight (c d : Eisenstein) : ℂ :=
  if primary d ∧ IsCoprime c d then cubicSymbol d c else 0


end CubicFirstMoment

end

end OAI
