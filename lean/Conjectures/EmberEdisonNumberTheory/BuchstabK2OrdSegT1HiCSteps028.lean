import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps028.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps028 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (289 - 287) (287 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_287 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_289) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (348 - 346) (346 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_346 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_348)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_289) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_348)
