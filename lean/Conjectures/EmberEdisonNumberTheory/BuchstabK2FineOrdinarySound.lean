import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound : ∀ {stepInv zBin N : ℕ} {bins18 : ℕ → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18}, 0 < stepInv → Even N → (∀ j, 1 ≤ j → j ≤ zBin → 0 < (bins18 j).survLo18 ∧ ((bins18 j).survLo18 : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.S28 : ℝ) ≤ BuchstabSwitchingK2.FiniteSlabs.oddPrimeBinSurvival (BuchstabSwitchingK2.FiniteSlabs.binLo stepInv j) (BuchstabSwitchingK2.FiniteSlabs.binHi stepInv j)) → (BuchstabSwitchingK2.FiniteSlabs.computeVolLo18 bins18 zBin : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.OrdS18 : ℝ) ≤ BuchstabSwitchingK2.FiniteSlabs.sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  intro stepInv zBin N bins18 hstep heven hbins
  exact BuchstabSwitchingK2.FiniteSlabs.computeVolLo18_le_sieveVolume_of_surv hstep heven hbins
