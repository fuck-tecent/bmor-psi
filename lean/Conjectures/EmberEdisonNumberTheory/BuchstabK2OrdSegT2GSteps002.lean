import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_14 15 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_15_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_15_6 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_15_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_15_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_20 21 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_21_3.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_21_4 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_21_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_21_4)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_15_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_21_4)
