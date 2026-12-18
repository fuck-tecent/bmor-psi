import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps015.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps015 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_49 50 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_50_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_50_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_50_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_50_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_56 57 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_57_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_57_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_57_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_57_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_50_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_57_1)
