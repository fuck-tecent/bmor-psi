import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps008 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (93 - 92) (92 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_92 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_93) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (165 - 163) (163 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_163 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_165)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_93) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_165)
