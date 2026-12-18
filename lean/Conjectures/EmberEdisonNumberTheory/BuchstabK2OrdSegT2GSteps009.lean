import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps009.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps009 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (167 - 165) (165 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_165 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_167) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (170 - 168) (168 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_168 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_170)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_167) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_170)
