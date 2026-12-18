import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (13 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_13) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_23 24 1 BuchstabSwitchingK2.FiniteSlabs.TrajT4.cpref_24_0 BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_23 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.cr_24_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 4) (44 - 43) (43 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_43 = BuchstabSwitchingK2.FiniteSlabs.TrajT4.c_44)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_13) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT4.crstep_24_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT4.cstep_44))
