import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps017.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps017 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_30 31 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_31_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_31_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_31_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_31_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_33 34 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_34_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_34_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_34_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_34_6)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_31_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_34_6)
