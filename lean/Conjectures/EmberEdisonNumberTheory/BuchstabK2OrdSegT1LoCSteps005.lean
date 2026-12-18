import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (49 - 48) (48 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_48 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_49) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_47 48 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_48_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_47 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_48_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (99 - 97) (97 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_97 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_99)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cstep_49) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_48_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cstep_99))
