import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_26 27 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_27_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_27_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_27_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_27_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_35 36 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_36_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_36_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_36_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_36_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_27_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_36_2)
