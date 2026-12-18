import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (78 - 77) (77 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_77 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_78) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (153 - 151) (151 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_151 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_153)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_78) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_153)
