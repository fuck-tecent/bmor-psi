import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps019.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps019 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_36 37 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_37_10.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_37_11 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_37_10 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_37_11) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_40 41 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_41_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_41_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_41_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_41_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_37_11) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_41_5)
