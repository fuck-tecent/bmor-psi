import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_18 19 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_19_2.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_19_3 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_19_2 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_19_3) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_26 27 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_27_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_27_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_27_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_27_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_19_3) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_27_1)
