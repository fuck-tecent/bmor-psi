import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps010.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps010 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_14 15 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_15_28.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_15_29 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_15_28 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_15_29) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_16 17 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_17_13.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_17_14 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_17_13 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_17_14)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_15_29) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_17_14)
