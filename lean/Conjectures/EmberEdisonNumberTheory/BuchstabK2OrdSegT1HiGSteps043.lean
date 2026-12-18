import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps043.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps043 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (265 - 264) (264 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_264 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_265) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 1962 (312 - 311) (311 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_311 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_312)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_265) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gstep_312)
