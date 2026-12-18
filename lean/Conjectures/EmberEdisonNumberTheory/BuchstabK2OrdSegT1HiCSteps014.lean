import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps014.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps014 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_42 43 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_43_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_43_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_43_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_43) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_49 50 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_50_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_49 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_50_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_43_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_50_0)
