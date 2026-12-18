import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_13_19.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_13_20 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_13_19 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_13_20) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_14 15 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_15_18.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_15_19 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_15_18 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_15)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_13_20) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_15_19)
