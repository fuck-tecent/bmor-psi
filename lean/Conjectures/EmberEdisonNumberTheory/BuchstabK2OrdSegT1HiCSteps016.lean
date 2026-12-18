import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps016.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps016 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_56 57 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_57_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_57_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_57_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_57_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_64 65 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_65_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_65_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_65_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_65_2)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_57_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_65_2)
