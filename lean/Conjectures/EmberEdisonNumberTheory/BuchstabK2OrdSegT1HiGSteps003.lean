import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_8_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_8_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_8_48.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_8_49 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_48 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_49)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_8_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_8_49)
