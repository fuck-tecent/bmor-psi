import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConditionalMain
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.FiniteSummands

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/InverseGoldbach.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann



theorem inverseGoldbach_of_published
    (P0 : PublishedProgressionInput) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hBonami : PublishedBonamiBound)
    (Hreal : PublishedRealZeroInput P0) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (Pexplicit : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT) : InverseGoldbach := by
  intro A B hA hB hfinite
  have hsum := (finite_symmDiff_iff A B).mp hfinite
  obtain ⟨hAinf, hBinf⟩ := infinite_summands hA hB hsum
  exact twoInfiniteSummandsImpossible_of_published P0 ls hsize hBonami Hreal hSiegel sieve
    CM CH hM hMH Z hD hR Pexplicit hPNT A B hAinf hBinf hsum

end Ostmann

end OAI
