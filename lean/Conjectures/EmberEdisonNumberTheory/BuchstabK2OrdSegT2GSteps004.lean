import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_29 30 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_30_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_30_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_30_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_30_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_38 39 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_39_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_39_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_39_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_39_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_30_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_39_1)
