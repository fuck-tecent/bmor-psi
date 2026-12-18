import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (11 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_11) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_21 22 1 BuchstabSwitchingK2.FiniteSlabs.TrajT4.gpref_22_0 BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_21 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_22_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_31 32 1 BuchstabSwitchingK2.FiniteSlabs.TrajT4.gpref_32_0 BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_31 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_32_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_11) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.grstep_22_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.grstep_32_0))
