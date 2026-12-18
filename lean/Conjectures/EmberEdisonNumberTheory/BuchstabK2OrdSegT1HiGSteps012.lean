import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps012.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps012 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_18 19 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_19_7.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_19_8 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_19_7 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_19_8) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_20 21 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_21_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_21_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_21_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_21_6)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_19_8) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_21_6)
