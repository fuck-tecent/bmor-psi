import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps014.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps014 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_22 23 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_23_9.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_23_10 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_23_9 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_23_10) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_24 25 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_25_15.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_25_16 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_25_15 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_25_16)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_23_10) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_25_16)
