import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReducedPublishedInputs
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityBlockCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutPage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_page_input
    (P : PublishedProgressionEstimate) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_real_zero_input P.toPublished ls hsize hSiegel
    sieve hD actualComplexZeroRegion

theorem inverseGoldbach_without_page_input
    (P : PublishedProgressionEstimate) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_real_zero_input P.toPublished ls hsize hSiegel
    sieve hD actualComplexZeroRegion

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainActualProgression.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_of_actual_progression
    (hP : ActualProgressionTheta) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_real_zero_input
    (progressionInput_of_actual_theta hP) ls hsize hSiegel sieve hD actualComplexZeroRegion

theorem inverseGoldbach_of_actual_progression
    (hP : ActualProgressionTheta) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_real_zero_input
    (progressionInput_of_actual_theta hP) ls hsize hSiegel sieve hD actualComplexZeroRegion

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutProgression.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def actualProgressionInput : PublishedProgressionInput :=
  progressionInput_of_actual_theta actualProgressionTheta

theorem twoInfiniteSummandsImpossible_without_progression_input
    (ls : PublishedAdditiveLargeSieve) (hsize : PublishedSummandSizeBound)
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_of_actual_progression
    actualProgressionTheta ls hsize hSiegel sieve hD

theorem inverseGoldbach_without_progression_input
    (ls : PublishedAdditiveLargeSieve) (hsize : PublishedSummandSizeBound)
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_of_actual_progression actualProgressionTheta ls hsize hSiegel sieve hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/MainWithoutAdditiveSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_additive_sieve
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_progression_input
    publishedAdditiveLargeSieve hsize hSiegel sieve hD

theorem inverseGoldbach_without_additive_sieve
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_progression_input publishedAdditiveLargeSieve hsize hSiegel sieve hD

end Ostmann

end OAI

end
