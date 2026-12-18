import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (83 - 82) (82 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_82 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_83) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (134 - 133) (133 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_133 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_134)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_83) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_134)
