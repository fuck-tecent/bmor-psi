import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (105 - 104) (104 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_104 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_105) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (150 - 149) (149 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_149 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_150)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_105) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_150)
