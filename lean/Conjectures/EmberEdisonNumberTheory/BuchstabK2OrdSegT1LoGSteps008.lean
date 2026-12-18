import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps008 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 919 (64 - 63) (63 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_63 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_64) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_59 60 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_60_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_60_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_60_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_60_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 919 (96 - 95) (95 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_95 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_96)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gstep_64) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_60_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gstep_96))
