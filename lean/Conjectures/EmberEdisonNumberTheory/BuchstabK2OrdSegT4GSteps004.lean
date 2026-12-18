import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (98 - 97) (97 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_97 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_98) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (132 - 130) (130 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_130 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_132)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_98) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_132)
