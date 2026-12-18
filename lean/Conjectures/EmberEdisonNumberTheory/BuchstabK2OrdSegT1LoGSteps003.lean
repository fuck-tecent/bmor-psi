import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_13_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_13_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_13_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_13_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_18 19 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_19_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_19_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_19_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_19_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_13_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_19_2)
