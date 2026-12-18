import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (100 - 99) (99 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_99 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_100) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (163 - 159) (159 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_159 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_163)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cstep_100) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cstep_163)
