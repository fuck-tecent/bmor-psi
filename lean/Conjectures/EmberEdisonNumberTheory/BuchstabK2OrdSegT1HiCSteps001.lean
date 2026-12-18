import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (2 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_2 3 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_3_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_2 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_3_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_6 7 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_7_16.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_7_17 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_7_16 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_7_17)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_2) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_3_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_7_17))
