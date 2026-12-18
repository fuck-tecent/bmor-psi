import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (5 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_5) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_8 9 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_9_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_8 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_9_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_14 15 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_15_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_15_5 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_15_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_15_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_5) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_9_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_15_5))
