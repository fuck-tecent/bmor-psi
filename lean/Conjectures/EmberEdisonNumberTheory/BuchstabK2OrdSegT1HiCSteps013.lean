import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps013.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps013 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_37 38 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_38_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_37 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_38_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_42 43 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_43_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_43_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_43_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_43_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_38_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_43_5)
