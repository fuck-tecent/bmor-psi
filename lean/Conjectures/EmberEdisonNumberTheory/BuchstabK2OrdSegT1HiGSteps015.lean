import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps015.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps015 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_24 25 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_25_16.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_25_17 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_25_16 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_25_17) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_27 28 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_28_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_28_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_28_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_28_7)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_25_17) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_28_7)
