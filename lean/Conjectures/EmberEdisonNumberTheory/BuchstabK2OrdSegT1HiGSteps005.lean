import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_8 9 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_9_39.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_9_40 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_39 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_40) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_10_34.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_10_35 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_10_34 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_10_35)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_9_40) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_10_35)
