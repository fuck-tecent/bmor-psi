import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_8_9.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_8_10 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_8_9 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_8_10) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_13_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_13_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_13_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_13_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_8_10) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_13_1)
