import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps022.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps022 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_48 49 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_49_7.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_49_8 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_49_7 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_49_8) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_53 54 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_54_2.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_54_3 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_54_2 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_54_3)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_49_8) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_54_3)
