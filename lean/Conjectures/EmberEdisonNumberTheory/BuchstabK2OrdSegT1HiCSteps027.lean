import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps027.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps027 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (240 - 239) (239 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_239 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_240) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (287 - 286) (286 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_286 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_287)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_240) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_287)
