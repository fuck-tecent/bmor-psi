import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound

/-- Validity of every high-precision ordinary bin in the K2 fine sieve. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18AllSound :
    BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
    (∀ j : ℕ, 1 ≤ j → j ≤ 76 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 16 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 16 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 174 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 132 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 170 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 348 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)) := by
  intro hGRH
  rcases Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound with ⟨h16Small, h8Small, h4Small, h2Small, h1Small⟩
  rcases Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound with ⟨h8Mid, h4Mid, h2Mid, h1Mid⟩
  rcases Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound hGRH with ⟨h8Grh, h4Grh, h2Grh, h1Grh⟩
  refine ⟨h16Small, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    by_cases h1 : j ≤ 73
    · exact h8Small j hj1 h1
    · by_cases h2 : j ≤ 152
      · exact h8Mid j (by lia) h2
      · exact h8Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 37
    · exact h4Small j hj1 h1
    · by_cases h2 : j ≤ 76
      · exact h4Mid j (by lia) h2
      · exact h4Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 19
    · exact h2Small j hj1 h1
    · by_cases h2 : j ≤ 38
      · exact h2Mid j (by lia) h2
      · exact h2Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 10
    · exact h1Small j hj1 h1
    · by_cases h2 : j ≤ 19
      · exact h1Mid j (by lia) h2
      · exact h1Grh j (by lia) hj2
