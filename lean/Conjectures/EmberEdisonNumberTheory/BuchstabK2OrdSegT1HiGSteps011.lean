import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps011.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps011 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_16 17 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_17_14.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_17_15 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_17_14 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_17_15) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_18 19 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_19_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_19_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_19_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_19_7)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_17_15) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_19_7)
