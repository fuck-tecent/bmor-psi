import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (6 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_8 9 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.cpref_9_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_8 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_9_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_17 18 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.cpref_18_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.cseg_18_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_18_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_18_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_6) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.crstep_9_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.crstep_18_1))
