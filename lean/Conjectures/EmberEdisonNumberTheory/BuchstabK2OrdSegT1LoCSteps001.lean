import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (3 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_3) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_3 4 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_4_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_4_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_10_3.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_10_4 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_10_3 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_10_4)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cstep_3) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_4_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_10_4))
