import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_5 6 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_6_21.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_6_22 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_6_21 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_6_22) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_8_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_8_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_8_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_6_22) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_8_1)
