import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps017.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps017 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_64 65 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_65_2.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_65_3 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_65_2 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_65) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_74 75 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_75_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_74 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_75_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_65_3) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_75_0)
