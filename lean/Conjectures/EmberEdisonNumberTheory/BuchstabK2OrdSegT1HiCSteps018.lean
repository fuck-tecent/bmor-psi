import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps018.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps018 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_74 75 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_75_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_75_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_75_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_75_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_84 85 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_85_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_85_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_85_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_85_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_75_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_85_1)
