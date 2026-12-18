import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps009.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps009 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_13 14 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_14_14.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_14_15 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_14_14 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_14_15) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_14 15 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_15_27.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_15_28 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_15_27 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_15_28)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_14_15) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_15_28)
