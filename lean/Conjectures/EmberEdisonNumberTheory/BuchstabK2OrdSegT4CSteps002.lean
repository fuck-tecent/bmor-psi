import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (45 - 44) (44 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_44 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_45) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (108 - 107) (107 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_107 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_108)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_45) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_108)
