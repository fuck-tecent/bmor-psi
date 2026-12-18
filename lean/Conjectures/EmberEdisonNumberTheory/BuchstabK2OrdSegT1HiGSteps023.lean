import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps023.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps023 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_53 54 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_54_3.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_54_4 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_54_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_54_4) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_58 59 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_59_3.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_59_4 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_59_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_59_4)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_54_4) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_59_4)
