import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (25 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_25) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_51 52 1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cpref_52_0 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_51 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cr_52_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (82 - 81) (81 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_81 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_82)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_25) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.crstep_52_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cstep_82))
