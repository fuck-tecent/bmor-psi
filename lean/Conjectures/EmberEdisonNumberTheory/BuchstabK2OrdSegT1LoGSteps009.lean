import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps009.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps009 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 919 (97 - 96) (96 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_96 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_97) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) 919 (163 - 159) (159 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_159 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_163)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gstep_97) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gstep_163)
