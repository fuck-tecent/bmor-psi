import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps008 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_13_2.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_13_3 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_13_2 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_13_3) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_13 14 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_14_13.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_14_14 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_14_13 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_14_14)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_13_3) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_14_14)
