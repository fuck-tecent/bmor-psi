import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_38 39 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_39_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_39_2 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_39_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_39_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_49 50 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_50_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_50_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_50_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_50_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_39_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_50_1)
