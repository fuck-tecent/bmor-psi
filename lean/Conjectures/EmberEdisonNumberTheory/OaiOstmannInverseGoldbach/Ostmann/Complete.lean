import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MainWithoutAdditiveSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeProof
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SiegelBoundProof
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveProof
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexDensityProof

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutSummandSize.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_summand_size
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_additive_sieve
    publishedSummandSizeBound hSiegel sieve hD

theorem inverseGoldbach_without_summand_size
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_additive_sieve publishedSummandSizeBound hSiegel sieve hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutSiegel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_siegel
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_summand_size publishedSiegelBound sieve hD

theorem inverseGoldbach_without_siegel
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_summand_size publishedSiegelBound sieve hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutQuadraticSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_quadratic_sieve
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_siegel publishedQuadraticLargeSieve hD

theorem inverseGoldbach_without_quadratic_sieve
    (hD : PublishedComplexZeroDensity actualCharacterZeros) : InverseGoldbach :=
  inverseGoldbach_without_siegel publishedQuadraticLargeSieve hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Complete.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem twoInfiniteSummandsImpossible : TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_quadratic_sieve publishedComplexZeroDensity


theorem inverseGoldbach : InverseGoldbach :=
  inverseGoldbach_without_quadratic_sieve publishedComplexZeroDensity

end Ostmann

end OAI

end
