import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound.Sound

/-- Validity of the 146 ordinary prime bins in the middle segment of the K2 fine range. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound :
    (∀ j : ℕ, 74 ≤ j → j ≤ 152 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j
        (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
    (∀ j : ℕ, 38 ≤ j → j ≤ 76 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j
        (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
    (∀ j : ℕ, 20 ≤ j → j ≤ 38 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j
        (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
    (∀ j : ℕ, 11 ≤ j → j ≤ 19 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j
        (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)) :=
  BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.bins18_u19_valid
