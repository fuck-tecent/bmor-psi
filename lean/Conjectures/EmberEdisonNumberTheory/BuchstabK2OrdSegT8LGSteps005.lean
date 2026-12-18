import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (151 - 150) (150 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_150 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_151) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (174 - 173) (173 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_173 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_174)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_151) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_174)
