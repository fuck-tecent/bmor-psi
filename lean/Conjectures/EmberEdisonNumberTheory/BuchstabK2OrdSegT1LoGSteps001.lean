import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 919 (2 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_3 4 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_4_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_4_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_8_8.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_8_9 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_8_8 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_8_9)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gstep_2) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_4_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_8_9))
