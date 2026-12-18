import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps007.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps007 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_10 11 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_11_36.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_11_37 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_11_36 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_11_37) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_13_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_13_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_13_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_13_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_11_37) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_13_2)
