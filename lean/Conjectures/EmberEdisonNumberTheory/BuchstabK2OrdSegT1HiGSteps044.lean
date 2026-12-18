import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps044.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps044 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (313 - 312) (312 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_312 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_313) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (348 - 347) (347 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_347 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_348)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_313) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_348)
