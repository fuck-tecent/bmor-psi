import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (1 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_1 2 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_2_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_2_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_5 6 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_6_20.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_6_21 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_6_20 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_6_21)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_1) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_2_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_6_21))
