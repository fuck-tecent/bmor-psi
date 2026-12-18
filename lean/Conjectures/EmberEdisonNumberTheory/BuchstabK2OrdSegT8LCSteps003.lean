import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (135 - 134) (134 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_134 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_135) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (174 - 173) (173 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_173 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_174)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_135) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_174)
