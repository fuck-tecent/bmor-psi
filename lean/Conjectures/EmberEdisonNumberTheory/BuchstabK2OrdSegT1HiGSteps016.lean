import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps016.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps016 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_27 28 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_28_7.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_28_8 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_28_7 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_28_8) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_30 31 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_31_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_31_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_31_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_31_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_28_8) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_31_5)
