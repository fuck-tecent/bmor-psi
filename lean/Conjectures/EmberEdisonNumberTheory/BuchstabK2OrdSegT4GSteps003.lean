import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (45 - 44) (44 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_44 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_45) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) 745 (97 - 96) (96 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_96 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_97)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_45) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.gstep_97)
