import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (44 - 43) (43 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_43 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_44) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_31 32 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT4.gpref_32_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT4.gseg_32_1 BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_32_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_32_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_44) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.grstep_32_1)
