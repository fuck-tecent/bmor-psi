import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussHeckeFunctionalEquation.Eisenstein
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime.GaussCharacters

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 

noncomputable section
open scoped BigOperators
open Module Complex UniqueFactorizationMonoid
noncomputable local instance oaiDecidableCubicGaussPrimeCharacters (p : Prop) : Decidable p :=
  Classical.propDecidable p

namespace CubicFirstMoment

open UniqueFactorizationMonoid
end CubicFirstMoment
end

end OAI
