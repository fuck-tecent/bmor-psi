import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_8_49.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_8_50 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_49 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_50) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_8 9 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_9_38.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_9_39 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_38 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_39)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_8_50) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_9_39)
