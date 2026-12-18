import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_21 22 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_22_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_21 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_22_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_29 30 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_30_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_29 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_30_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_22_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_30_0)
