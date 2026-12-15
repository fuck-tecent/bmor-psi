import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhRangeSound

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound :
BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
(∀ j : ℕ, 153 ≤ j → j ≤ 174 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
(∀ j : ℕ, 77 ≤ j → j ≤ 132 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
(∀ j : ℕ, 39 ≤ j → j ≤ 170 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
(∀ j : ℕ, 20 ≤ j → j ≤ 348 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)) := by
  intro hGRH
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.bins18_grh_tail_valid_of_grh hGRH
