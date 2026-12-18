import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_18 19 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_19_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_19_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_19_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_19_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_30 31 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_31_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_31_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_31_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_31)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_19_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_31_1)
