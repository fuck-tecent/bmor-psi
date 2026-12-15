import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith :
    ∀ {rNum rDen eNum eDen : ℕ} {target : BuchstabSwitchingK2.FiniteSlabs.SciHi},
      BuchstabSwitchingK2.FiniteSlabs.checkRatExpNegLeSci rNum rDen eNum eDen target = true →
      0 ≤ target.mant ∧
        ((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤
          (target.mant : ℝ) * (10 : ℝ) ^ target.exp10 := by
  intro rNum rDen eNum eDen target h
  exact BuchstabSwitchingK2.FiniteSlabs.checkRatExpNegLeSci_sound h
