import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps013.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps013 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_20 21 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_21_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_21_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_21_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_21_7) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_22 23 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_23_8.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_23_9 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_23_8 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_23_9)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_21_7) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_23_9)
