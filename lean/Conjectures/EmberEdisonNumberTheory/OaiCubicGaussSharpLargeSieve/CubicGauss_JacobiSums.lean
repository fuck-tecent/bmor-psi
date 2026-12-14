import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSharpLargeSieve.CubicGauss_Conjugation
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSharpLargeSieve.CubicGauss_PrimaryFactors
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime.Jacobi

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 

noncomputable section
open scoped BigOperators
open Module Complex UniqueFactorizationMonoid
noncomputable local instance oaiDecidableCubicGaussJacobiSums (p : Prop) : Decidable p :=
  Classical.propDecidable p

namespace CubicFirstMoment

end CubicFirstMoment
end

end OAI
