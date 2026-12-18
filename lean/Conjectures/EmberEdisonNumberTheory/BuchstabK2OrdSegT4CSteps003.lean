import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (109 - 108) (108 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_108 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_109) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (132 - 130) (130 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_130 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_132)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_109) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_132)
