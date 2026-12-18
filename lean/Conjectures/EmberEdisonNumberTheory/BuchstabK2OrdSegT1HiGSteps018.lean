import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps018.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps018 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_33 34 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_34_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_34_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_34_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_34_7) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_36 37 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_37_9.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_37_10 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_37_9 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_37_10)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_34_7) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_37_10)
