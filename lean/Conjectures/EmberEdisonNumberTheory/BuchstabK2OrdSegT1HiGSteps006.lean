import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_10_35.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_10_36 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_10_35 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_10_36) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_10 11 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_11_35.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_11_36 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_11_35 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_11_36)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_10_36) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_11_36)
